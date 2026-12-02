/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.CpaPureStages
public import CSLibExt.Crypto.PublicKey.SemanticSecurity
public import CSLibExt.Privacy.FingerprintingCode

/-!
# Nested encryption is secure when all but one key is revealed

For a cipher `E` whose ciphertexts are messages, the `t`-fold nested cipher encrypts with `t`
independent keys in turn, `E_t((k₁, …, k_t), m) = E(k_t, ⋯ E(k₁, m))`, and decrypts with the keys
in the reverse order (Boneh and Shoup, §2.4). In Boneh and Shoup's nested-encryption game the
adversary chooses two challenge messages and the index `d` of the one key it is not given, and
receives an encryption of one of the two messages together with all the other keys; their
Theorem 2.12 says that nesting a semantically secure cipher stays secure in this game. Their proof
turns a nested adversary `A` into a semantic-security adversary `B` that draws the keys other than
the `d`-th itself, applies the layers before `d` to both messages, submits the two results as its
challenge pair, and applies the layers after `d` to the challenge ciphertext. The semantic-security
game only admits challenge pairs of equal length (Attack Game 2.1 and Remark 2.1), and `B`'s pair
need not have equal lengths: the reduction needs `E` to *preserve admissibility*, and the statement
fails without that hypothesis.

This file works with private-key schemes `SymmEncScheme M K M` (ciphertexts in the message type,
any key distribution, possibly randomized encryption, decryption used only by the nested cipher's
own decryption) and with an arbitrary admissibility predicate `Adm` on challenge pairs, which
generalizes the equal-length rule as in
`cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero`. The framework's
one-time semantic-security game (Attack Game 2.1) is `cpaExp` against a `CPAAdversary` that makes
no encryption query, and Boneh and Shoup's advantage `SSadv[B] = |Pr[W₀] - Pr[W₁]|` is
`advantage (cpaExp S B false) (cpaExp S B true)`.

* `nested S t`: the `t`-fold nested cipher, with `t` independent keys drawn from `Gen`.
* `NestedAdversary`, `nestedExp`: the nested-encryption game. The adversary's view of the keys is
  `reveal ks d`, all keys but the `d`-th, with `none` in place of the `d`-th.
* `PreservesAdmissible S Adm`: any two encryptions of an `Adm` pair under one key in the support of
  `Gen` form an `Adm` pair.
* `NestedAdversary.toSSAdversary`: Boneh and Shoup's reduction `B`, a `CPAAdversary` that makes no
  encryption query. Framework adversaries are deterministic functions of coins drawn up front, so
  a reduction can run the encryption algorithm only when its randomness is explicit, as in
  `CSLibExt.Crypto.SymmetricKey.EncryptThenMac`: the reduction and the security statements are
  for schemes with `Enc_k(m) = encR k m ω` for `ω ← ρ`. Every scheme whose encryption algorithm
  reads a random tape has this form, and a deterministic cipher is the case of a one-point `ρ`.
* `revealedPKE S t d`: the nested cipher with all keys but the `d`-th revealed, as a public-key
  scheme whose public key is the vector of revealed keys, so that semantic security with error `ε`
  (`SemanticallySecure`, Goldreich's Definition 5.2.2 in concrete form) applies to it.
* `nestedEncryption_secure`: the theorem. For a scheme `S` with explicit encryption randomness,
  every nested adversary `A` has exactly the advantage of `A.toSSAdversary`, which submits only
  `Adm` pairs when `S` preserves `Adm` and `A` submits only `Adm` pairs. So if `S` preserves `Adm`
  and every zero-query adversary submitting only `Adm` pairs has advantage at most `ε` against
  `S`, then every nested adversary submitting only `Adm` pairs has advantage at most `ε`, for
  every number of layers and every choice of the hidden index; for the equal-length rule of a
  length function on a nonempty message type, `revealedPKE S t d` is then semantically secure with
  error `ε`, for every `t` and `d` and every coin distribution, information type and target type.
  A scheme whose ciphertext lengths are a function of the message length preserves the
  equal-length rule. Without admissibility preservation the statement fails: the cipher `swapPad`
  on `Bool × Bool` gives advantage `0` to every zero-query adversary that submits pairs of equal
  length, yet an adversary against its two-layer nesting that submits a pair of equal length and
  is given the inner key has advantage `1`.

The framework has no cost model. The reduction `B` is an explicit construction: besides one run of
`A`, it draws the keys and randomness of all layers and evaluates `encR` once per layer before `d`
on each of the two messages and once per layer after `d`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  §2.2.2 (Attack Game 2.1, Definition 2.2, Remark 2.1), §2.4 (Theorem 2.12) and Exercise 2.15.
  <https://toc.cryptobook.us/book.pdf>
* O. Goldreich, *Foundations of Cryptography, Vol. II: Basic Applications*, Cambridge University
  Press, 2004, Section 5.2.
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricKey.NestedEncryption

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.SemanticSecurity
open CSLibExt.Privacy.Fingerprinting (pmfIID)

universe u v w w'

/-! ### Independent draws

The keys of the nested cipher, and the randomness of its layers, are independent draws
`pmfIID μ t`. -/

section Vectors

variable {α β : Type*}

-- Every entry of a vector drawn by `pmfIID μ t` lies in the support of `μ`.
theorem apply_mem_support_of_mem_support_pmfIID (μ : PMF α) :
    ∀ {t : ℕ} {v : Fin t → α}, v ∈ (pmfIID μ t).support → ∀ j, v j ∈ μ.support
  | 0, _, _, j => j.elim0
  | t + 1, v, hv, j => by
    simp only [pmfIID, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hv
    obtain ⟨a, ha, w, hw, rfl⟩ := hv
    induction j using Fin.cases with
    | zero => simpa using ha
    | succ j => simpa using apply_mem_support_of_mem_support_pmfIID μ hw j

-- Drawing one entry of a vector drawn by `pmfIID μ t` again from `μ` leaves its law unchanged.
theorem pmfIID_bind_map_update (μ : PMF α) :
    ∀ {t : ℕ} (j : Fin t),
      ((pmfIID μ t).bind fun v => μ.map fun a => Function.update v j a) = pmfIID μ t
  | 0, j => j.elim0
  | t + 1, j => by
    induction j using Fin.cases with
    | zero =>
      simp only [pmfIID, PMF.bind_bind, PMF.bind_map, Function.comp_def, Fin.update_cons_zero,
        PMF.bind_const]
      simp only [← PMF.bind_pure_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _
    | succ j =>
      simp only [pmfIID, PMF.bind_bind, PMF.bind_map, Function.comp_def, ← Fin.cons_update]
      congr 1
      funext a
      conv_rhs => rw [← pmfIID_bind_map_update μ j]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

-- The entry `j` of a vector drawn by `pmfIID μ t` is independent of the other entries.
theorem pmfIID_bind_eq_bind (μ : PMF α) {t : ℕ} (j : Fin t) (F : α → (Fin t → α) → PMF β)
    (hF : ∀ a v a', F a (Function.update v j a') = F a v) :
    ((pmfIID μ t).bind fun v => F (v j) v) = μ.bind fun a => (pmfIID μ t).bind (F a) := by
  conv_lhs => rw [← pmfIID_bind_map_update μ j]
  rw [PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, Function.update_self, hF]
  exact PMF.bind_comm _ _ _

-- The `map` form of `pmfIID_bind_eq_bind`.
theorem pmfIID_map_eq_bind (μ : PMF α) {t : ℕ} (j : Fin t) (G : α → (Fin t → α) → β)
    (hG : ∀ a v a', G a (Function.update v j a') = G a v) :
    ((pmfIID μ t).map fun v => G (v j) v) = μ.bind fun a => (pmfIID μ t).map (G a) := by
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  exact pmfIID_bind_eq_bind μ j (fun a v => PMF.pure (G a v)) fun a v a' => by rw [hG]

end Vectors

/-! ### The nested cipher and its game -/

section Nested

variable {M K Rnd R : Type*}

/-- **The `t`-fold nested cipher** (Boneh and Shoup, §2.4). For a private-key scheme `S` whose
ciphertexts are messages, `nested S t` draws its keys `ks : Fin t → K` as `t` independent keys
from `Gen`, encrypts a message by encrypting it with `ks 0`, the result with `ks 1`, and so on up
to `ks (t - 1)`, so that `E_t((k₁, …, k_t), m) = E(k_t, ⋯ E(k₁, m))` with `kᵢ = ks (i - 1)` (for
`t = 0` it returns the message), and decrypts with the keys in the reverse order, failing (`⊥`) as
soon as one decryption fails.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.4. -/
noncomputable def nested (S : SymmEncScheme M K M) (t : ℕ) : SymmEncScheme M (Fin t → K) M where
  gen := pmfIID S.gen t
  enc ks m := (List.finRange t).foldlM (fun c j => S.enc (ks j) c) m
  dec ks c := (List.finRange t).reverse.foldlM (fun c j => S.dec (ks j) c) c

-- Nesting preserves correctness.
theorem correct_nested {S : SymmEncScheme M K M} (hS : S.Correct) (t : ℕ) :
    (nested S t).Correct := by
  intro ks hks m c hc
  have hk := apply_mem_support_of_mem_support_pmfIID S.gen hks
  suffices h : ∀ (js : List (Fin t)) (m c : M),
      c ∈ (js.foldlM (fun c j => S.enc (ks j) c) m).support →
        js.reverse.foldlM (fun c j => S.dec (ks j) c) c = some m from h _ m c hc
  intro js
  induction js with
  | nil =>
    intro m c hc
    change c ∈ (PMF.pure m).support at hc
    rw [PMF.mem_support_pure_iff] at hc
    subst hc
    rfl
  | cons j js ih =>
    intro m c hc
    change c ∈ ((S.enc (ks j) m).bind fun c₁ => js.foldlM (fun c j => S.enc (ks j) c) c₁).support
      at hc
    rw [PMF.mem_support_bind_iff] at hc
    obtain ⟨c₁, hc₁, hc⟩ := hc
    rw [List.reverse_cons, List.foldlM_append, ih c₁ c hc]
    simpa using hS (ks j) (hk j) m c₁ hc₁

-- All keys but the `d`-th, with `none` in place of the `d`-th.
def reveal {t : ℕ} (ks : Fin t → K) (d : Fin t) : Fin t → Option K :=
  fun j => if j = d then none else some (ks j)

-- `reveal ks d` does not depend on the `d`-th key.
theorem reveal_congr {t : ℕ} {ks ks' : Fin t → K} {d : Fin t} (h : ∀ j, j ≠ d → ks j = ks' j) :
    reveal ks d = reveal ks' d := by
  funext j
  by_cases hj : j = d
  · simp [reveal, hj]
  · simp [reveal, hj, h j hj]

/-- **An adversary in the nested-encryption game** against a `t`-fold nested cipher (Boneh and
Shoup, §2.4, the experiments before Theorem 2.12). With coins `r` drawn from `coins`, it chooses
two challenge messages and the index `d` of the one key it is not given (`choose r`); given all
keys but the `d`-th, as a vector with `none` at `d`, and the challenge ciphertext, it outputs a
bit (`guess r`).

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.4. -/
structure NestedAdversary (M K R : Type*) (t : ℕ) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The two challenge messages and the index of the hidden key. -/
  choose : R → (M × M) × Fin t
  /-- The output bit, from the revealed keys and the challenge ciphertext. -/
  guess : R → (Fin t → Option K) → M → Bool

/-- **The nested-encryption experiment** with challenge bit `b` (Boneh and Shoup, §2.4,
Experiment `b` before Theorem 2.12). Draw the adversary's coins `r`, which fix its challenge
messages `(m₀, m₁)` and the index `d` of the hidden key, then `t` independent keys `ks` from
`Gen` and a ciphertext `c` of `m_b` under the nested cipher `nested S t`; output the adversary's
bit on all keys but the `d`-th (`reveal ks d`) and on `c`. Boneh and Shoup's advantage
`NE(t)adv[A, E] = |Pr[W₀] - Pr[W₁]|` is `advantage (nestedExp S A false) (nestedExp S A true)`.
The experiment does not check the challenge pair; the security bounds are stated for adversaries
whose pairs are admissible.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.4. -/
noncomputable def nestedExp (S : SymmEncScheme M K M) {t : ℕ} (A : NestedAdversary M K R t)
    (b : Bool) : PMF Bool :=
  A.coins.bind fun r => (nested S t).gen.bind fun ks =>
    ((nested S t).enc ks (pick (A.choose r).1 b)).map fun c =>
      A.guess r (reveal ks (A.choose r).2) c

-- The nested adversary chooses an `Adm` pair at every coin value in the support.
def NestedAdversary.Admissible {t : ℕ} (Adm : M → M → Prop) (A : NestedAdversary M K R t) :
    Prop :=
  ∀ r ∈ A.coins.support, Adm (A.choose r).1.1 (A.choose r).1.2

-- The CPA adversary submits an `Adm` pair at every coin value in the support, as in
-- `cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero`.
def SubmitsAdmissible {C : Type*} (Adm : M → M → Prop) (B : CPAAdversary M C R) : Prop :=
  ∀ σ ∈ B.coins.support, ∀ out, B.run σ = OracleComp.done out → Adm out.1.1 out.1.2

/-- **Admissibility preservation** for a private-key scheme `S` whose ciphertexts are messages and
a predicate `Adm` on challenge pairs: for every key `k` in the support of `Gen` and every pair
`(m₀, m₁)` with `Adm m₀ m₁`, every ciphertext of `m₀` under `k` and every ciphertext of `m₁` under
`k` (in the supports of `Enc_k(m₀)` and `Enc_k(m₁)`) form an `Adm` pair. For the equal-length
rule this holds when the length of every ciphertext of a message is a function of the length of
the message. -/
def PreservesAdmissible (S : SymmEncScheme M K M) (Adm : M → M → Prop) : Prop :=
  ∀ k ∈ S.gen.support, ∀ m₀ m₁, Adm m₀ m₁ →
    ∀ c₀ ∈ (S.enc k m₀).support, ∀ c₁ ∈ (S.enc k m₁).support, Adm c₀ c₁

/-! ### The reduction -/

-- The layers `js` of the nested cipher with explicit randomness: apply `encR (ks j) · (ωs j)` for
-- the indices `j` of `js` in turn.
def layers (encR : K → M → Rnd → M) {t : ℕ} (ks : Fin t → K) (ωs : Fin t → Rnd)
    (js : List (Fin t)) (m : M) : M :=
  js.foldl (fun c j => encR (ks j) c (ωs j)) m

-- The layers read only the keys and randomness of their indices.
theorem layers_congr (encR : K → M → Rnd → M) {t : ℕ} {ks ks' : Fin t → K}
    {ωs ωs' : Fin t → Rnd} :
    ∀ {js : List (Fin t)}, (∀ i ∈ js, ks i = ks' i ∧ ωs i = ωs' i) →
      ∀ m, layers encR ks ωs js m = layers encR ks' ωs' js m
  | [], _, _ => rfl
  | j :: js, h, m => by
    simp only [layers, List.foldl_cons]
    rw [(h j List.mem_cons_self).1, (h j List.mem_cons_self).2]
    exact layers_congr encR (fun i hi => h i (List.mem_cons_of_mem j hi)) _

-- With explicit encryption randomness, encrypting along distinct layers is applying them to
-- independent randomness.
theorem foldlM_enc_eq_map (S : SymmEncScheme M K M) (ρ : PMF Rnd) (encR : K → M → Rnd → M)
    (hS : ∀ k m, S.enc k m = ρ.map (encR k m)) {t : ℕ} (ks : Fin t → K) :
    ∀ {js : List (Fin t)}, js.Nodup → ∀ m,
      js.foldlM (fun c j => S.enc (ks j) c) m =
        (pmfIID ρ t).map fun ωs => layers encR ks ωs js m
  | [], _, m => by
    change PMF.pure m = _
    exact (PMF.map_const (p := pmfIID ρ t) (b := m)).symm
  | j :: js, hjs, m => by
    rw [List.nodup_cons] at hjs
    change (S.enc (ks j) m).bind (fun c => js.foldlM (fun c j => S.enc (ks j) c) c) = _
    simp only [foldlM_enc_eq_map S ρ encR hS ks hjs.2]
    rw [hS, PMF.bind_map]
    exact (pmfIID_map_eq_bind ρ j (fun ω ωs => layers encR ks ωs js (encR (ks j) m ω))
      fun ω ωs ω' => layers_congr encR (fun i hi => ⟨rfl, Function.update_of_ne
        (fun (h : i = j) => hjs.1 (h ▸ hi)) _ _⟩) _).symm

-- The nested cipher with explicit encryption randomness.
theorem nested_enc_eq_map (S : SymmEncScheme M K M) (ρ : PMF Rnd) (encR : K → M → Rnd → M)
    (hS : ∀ k m, S.enc k m = ρ.map (encR k m)) {t : ℕ} (ks : Fin t → K) (m : M) :
    (nested S t).enc ks m = (pmfIID ρ t).map fun ωs => layers encR ks ωs (List.finRange t) m :=
  foldlM_enc_eq_map S ρ encR hS ks (List.nodup_finRange t) m

-- The layers before `d`, the layer `d` and the layers after `d`.
theorem finRange_split {t : ℕ} (d : Fin t) :
    (List.finRange t).take d ++ d :: (List.finRange t).drop (d + 1) = List.finRange t := by
  have hlen : (d : ℕ) < (List.finRange t).length := by simp
  conv_rhs => rw [← List.take_append_drop d (List.finRange t), List.drop_eq_getElem_cons hlen]
  simp

theorem notMem_take_drop {t : ℕ} (d : Fin t) :
    d ∉ (List.finRange t).take d ∧ d ∉ (List.finRange t).drop (d + 1) := by
  have h := List.nodup_finRange t
  rw [← finRange_split d, List.nodup_append, List.nodup_cons] at h
  exact ⟨fun hd => h.2.2 d hd d List.mem_cons_self rfl, h.2.1.1⟩

-- The layers `0, …, d - 1`.
def innerLayers (encR : K → M → Rnd → M) {t : ℕ} (ks : Fin t → K) (ωs : Fin t → Rnd)
    (d : Fin t) (m : M) : M :=
  layers encR ks ωs ((List.finRange t).take d) m

-- The layers `d + 1, …, t - 1`.
def outerLayers (encR : K → M → Rnd → M) {t : ℕ} (ks : Fin t → K) (ωs : Fin t → Rnd)
    (d : Fin t) (c : M) : M :=
  layers encR ks ωs ((List.finRange t).drop (d + 1)) c

theorem layers_finRange_eq (encR : K → M → Rnd → M) {t : ℕ} (ks : Fin t → K)
    (ωs : Fin t → Rnd) (d : Fin t) (m : M) :
    layers encR ks ωs (List.finRange t) m =
      outerLayers encR ks ωs d (encR (ks d) (innerLayers encR ks ωs d m) (ωs d)) := by
  conv_lhs => rw [← finRange_split d]
  simp only [layers, List.foldl_append, List.foldl_cons, innerLayers, outerLayers]

theorem innerLayers_congr (encR : K → M → Rnd → M) {t : ℕ} {ks ks' : Fin t → K}
    {ωs ωs' : Fin t → Rnd} {d : Fin t} (h : ∀ j, j ≠ d → ks j = ks' j ∧ ωs j = ωs' j)
    (m : M) : innerLayers encR ks ωs d m = innerLayers encR ks' ωs' d m :=
  layers_congr encR (fun j hj => h j fun hjd => by subst hjd; exact (notMem_take_drop j).1 hj) m

theorem outerLayers_congr (encR : K → M → Rnd → M) {t : ℕ} {ks ks' : Fin t → K}
    {ωs ωs' : Fin t → Rnd} {d : Fin t} (h : ∀ j, j ≠ d → ks j = ks' j ∧ ωs j = ωs' j)
    (c : M) : outerLayers encR ks ωs d c = outerLayers encR ks' ωs' d c :=
  layers_congr encR (fun j hj => h j fun hjd => by subst hjd; exact (notMem_take_drop j).2 hj) c

/-- **The one-time semantic-security adversary built from a nested-encryption adversary** (Boneh
and Shoup, proof of Theorem 2.12; Exercise 2.15 for two layers), for a scheme with explicit
encryption randomness `Enc_k(m) = encR k m ω`, `ω ← ρ`, and keys drawn from `gen`. Its coins are
coins `r` of `A`, `t` independent keys `ks` drawn from `gen` and `t` independent randomness values
`ωs` drawn from `ρ`. With `((m₀, m₁), d) = A.choose r`, it submits, without querying its
encryption oracle, the pair obtained by applying the layers `0, …, d - 1` to `m₀` and to `m₁`
with the keys `ks` and the randomness `ωs`; on the challenge ciphertext `c` it applies the layers
`d + 1, …, t - 1` and outputs `A`'s bit on the result and on all keys but the `d`-th
(`reveal ks d`). It never uses `ks d` or `ωs d`: the challenger's key and randomness take their
place.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.4 (Theorem 2.12) and Exercise 2.15. -/
noncomputable def NestedAdversary.toSSAdversary {t : ℕ} (A : NestedAdversary M K R t)
    (gen : PMF K) (ρ : PMF Rnd) (encR : K → M → Rnd → M) :
    CPAAdversary M M (R × (Fin t → K) × (Fin t → Rnd)) where
  coins := A.coins.bind fun r => (pmfIID gen t).bind fun ks =>
    (pmfIID ρ t).map fun ωs => (r, ks, ωs)
  run σ := OracleComp.done
    ((innerLayers encR σ.2.1 σ.2.2 (A.choose σ.1).2 (A.choose σ.1).1.1,
      innerLayers encR σ.2.1 σ.2.2 (A.choose σ.1).2 (A.choose σ.1).1.2),
     fun c => OracleComp.done (A.guess σ.1 (reveal σ.2.1 (A.choose σ.1).2)
        (outerLayers encR σ.2.1 σ.2.2 (A.choose σ.1).2 c)))

-- The two stages of `A.toSSAdversary` make no query.
theorem toSSAdversary_run {t : ℕ} (A : NestedAdversary M K R t) (gen : PMF K) (ρ : PMF Rnd)
    (encR : K → M → Rnd → M) (σ : R × (Fin t → K) × (Fin t → Rnd)) :
    (A.toSSAdversary gen ρ encR).run σ = OracleComp.done
      ((innerLayers encR σ.2.1 σ.2.2 (A.choose σ.1).2 (A.choose σ.1).1.1,
        innerLayers encR σ.2.1 σ.2.2 (A.choose σ.1).2 (A.choose σ.1).1.2),
       fun c => OracleComp.done (A.guess σ.1 (reveal σ.2.1 (A.choose σ.1).2)
          (outerLayers encR σ.2.1 σ.2.2 (A.choose σ.1).2 c))) := rfl

-- `A.toSSAdversary` makes no encryption query, so it plays the one-time game.
theorem toSSAdversary_queryBounded {t : ℕ} (A : NestedAdversary M K R t) (gen : PMF K)
    (ρ : PMF Rnd) (encR : K → M → Rnd → M) : (A.toSSAdversary gen ρ encR).QueryBounded 0 :=
  fun _ _ => trivial

-- For one message `x` and one hidden index `d`: drawing the keys and encrypting `x` with the
-- nested cipher is drawing the keys and the randomness of the layers, applying the layers before
-- `d`, encrypting the result under a fresh key, and applying the layers after `d`.
theorem bind_enc_map_eq (S : SymmEncScheme M K M) (ρ : PMF Rnd) (encR : K → M → Rnd → M)
    (hS : ∀ k m, S.enc k m = ρ.map (encR k m)) {t : ℕ} (d : Fin t) (x : M)
    (g : (Fin t → Option K) → M → Bool) :
    ((pmfIID S.gen t).bind fun ks => ((nested S t).enc ks x).map (g (reveal ks d))) =
      (pmfIID S.gen t).bind fun ks => (pmfIID ρ t).bind fun ωs =>
        (S.gen.bind fun k => S.enc k (innerLayers encR ks ωs d x)).map
          fun c => g (reveal ks d) (outerLayers encR ks ωs d c) := by
  let Φ : K → Rnd → (Fin t → K) → (Fin t → Rnd) → Bool := fun k ω ks ωs =>
    g (reveal ks d) (outerLayers encR ks ωs d (encR k (innerLayers encR ks ωs d x) ω))
  have hG : ∀ k ω ks ωs ω', Φ k ω ks (Function.update ωs d ω') = Φ k ω ks ωs := by
    intro k ω ks ωs ω'
    have h : ∀ j, j ≠ d → ks j = ks j ∧ Function.update ωs d ω' j = ωs j :=
      fun j hj => ⟨rfl, Function.update_of_ne hj _ _⟩
    simp only [Φ, innerLayers_congr encR h, outerLayers_congr encR h]
  have hF : ∀ k ω ks ωs k', Φ k ω (Function.update ks d k') ωs = Φ k ω ks ωs := by
    intro k ω ks ωs k'
    have h : ∀ j, j ≠ d → Function.update ks d k' j = ks j ∧ ωs j = ωs j :=
      fun j hj => ⟨Function.update_of_ne hj _ _, rfl⟩
    simp only [Φ, innerLayers_congr encR h, outerLayers_congr encR h,
      reveal_congr fun j hj => (h j hj).1]
  calc ((pmfIID S.gen t).bind fun ks => ((nested S t).enc ks x).map (g (reveal ks d)))
      = (pmfIID S.gen t).bind fun ks => (pmfIID ρ t).map fun ωs => Φ (ks d) (ωs d) ks ωs := by
        simp only [nested_enc_eq_map S ρ encR hS, PMF.map_comp, Function.comp_def,
          layers_finRange_eq encR _ _ d, Φ]
    _ = (pmfIID S.gen t).bind fun ks => ρ.bind fun ω =>
          (pmfIID ρ t).map fun ωs => Φ (ks d) ω ks ωs := by
        congr 1
        funext ks
        exact pmfIID_map_eq_bind ρ d (fun ω ωs => Φ (ks d) ω ks ωs) fun ω ωs ω' => hG _ _ _ _ _
    _ = S.gen.bind fun k => (pmfIID S.gen t).bind fun ks => ρ.bind fun ω =>
          (pmfIID ρ t).map fun ωs => Φ k ω ks ωs :=
        pmfIID_bind_eq_bind S.gen d
          (fun k ks => ρ.bind fun ω => (pmfIID ρ t).map fun ωs => Φ k ω ks ωs)
          fun k ks k' => by simp only [hF]
    _ = S.gen.bind fun k => (pmfIID S.gen t).bind fun ks => (pmfIID ρ t).bind fun ωs =>
          ρ.map fun ω => Φ k ω ks ωs := by
        congr 1; funext k; congr 1; funext ks
        simp only [← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _
    _ = (pmfIID S.gen t).bind fun ks => S.gen.bind fun k => (pmfIID ρ t).bind fun ωs =>
          ρ.map fun ω => Φ k ω ks ωs := PMF.bind_comm _ _ _
    _ = (pmfIID S.gen t).bind fun ks => (pmfIID ρ t).bind fun ωs => S.gen.bind fun k =>
          ρ.map fun ω => Φ k ω ks ωs := by
        congr 1; funext ks; exact PMF.bind_comm _ _ _
    _ = _ := by
        simp only [hS, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rfl

-- Experiment `b` of the nested game is Experiment `b` of the one-time game against
-- `A.toSSAdversary`.
theorem nestedExp_eq_cpaExp (S : SymmEncScheme M K M) (ρ : PMF Rnd) (encR : K → M → Rnd → M)
    (hS : ∀ k m, S.enc k m = ρ.map (encR k m)) {t : ℕ} (A : NestedAdversary M K R t)
    (b : Bool) : nestedExp S A b = cpaExp S (A.toSSAdversary S.gen ρ encR) b := by
  rw [cpaExp_eq_bind_map_of_run_eq_pure S _ (toSSAdversary_run A S.gen ρ encR) b]
  simp only [nestedExp, NestedAdversary.toSSAdversary, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun r => ?_)
  have hp : ∀ ks ωs, pick (innerLayers encR ks ωs (A.choose r).2 (A.choose r).1.1,
      innerLayers encR ks ωs (A.choose r).2 (A.choose r).1.2) b =
      innerLayers encR ks ωs (A.choose r).2 (pick (A.choose r).1 b) := fun ks ωs => by
    cases b <;> rfl
  simp only [hp]
  exact bind_enc_map_eq S ρ encR hS (A.choose r).2 (pick (A.choose r).1 b) (A.guess r)

-- Boneh and Shoup's `NE(t)adv[A, E] = SSadv[B, E]`.
theorem advantage_nestedExp_eq (S : SymmEncScheme M K M) (ρ : PMF Rnd)
    (encR : K → M → Rnd → M) (hS : ∀ k m, S.enc k m = ρ.map (encR k m)) {t : ℕ}
    (A : NestedAdversary M K R t) :
    advantage (nestedExp S A false) (nestedExp S A true) =
      advantage (cpaExp S (A.toSSAdversary S.gen ρ encR) false)
        (cpaExp S (A.toSSAdversary S.gen ρ encR) true) := by
  rw [nestedExp_eq_cpaExp S ρ encR hS, nestedExp_eq_cpaExp S ρ encR hS]

-- Admissibility preservation carries an `Adm` pair through any layers.
theorem layers_admissible (S : SymmEncScheme M K M) (ρ : PMF Rnd) (encR : K → M → Rnd → M)
    (hS : ∀ k m, S.enc k m = ρ.map (encR k m)) {Adm : M → M → Prop}
    (hP : PreservesAdmissible S Adm) {t : ℕ} {ks : Fin t → K} {ωs : Fin t → Rnd}
    (hks : ∀ j, ks j ∈ S.gen.support) (hωs : ∀ j, ωs j ∈ ρ.support) :
    ∀ (js : List (Fin t)) {x₀ x₁ : M}, Adm x₀ x₁ →
      Adm (layers encR ks ωs js x₀) (layers encR ks ωs js x₁)
  | [], _, _, h => h
  | j :: js, x₀, x₁, h => by
    have hmem : ∀ x, encR (ks j) x (ωs j) ∈ (S.enc (ks j) x).support := fun x => by
      rw [hS]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨ωs j, hωs j, rfl⟩
    exact layers_admissible S ρ encR hS hP hks hωs js
      (hP (ks j) (hks j) x₀ x₁ h _ (hmem x₀) _ (hmem x₁))

-- If `S` preserves `Adm` and `A` chooses only `Adm` pairs, `A.toSSAdversary` submits only `Adm`
-- pairs.
theorem toSSAdversary_submitsAdmissible (S : SymmEncScheme M K M) (ρ : PMF Rnd)
    (encR : K → M → Rnd → M) (hS : ∀ k m, S.enc k m = ρ.map (encR k m))
    {Adm : M → M → Prop} (hP : PreservesAdmissible S Adm) {t : ℕ}
    (A : NestedAdversary M K R t) (hA : A.Admissible Adm) :
    SubmitsAdmissible Adm (A.toSSAdversary S.gen ρ encR) := by
  intro σ hσ out hout
  simp only [NestedAdversary.toSSAdversary, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hσ
  obtain ⟨r, hr, ks, hks, ωs, hωs, rfl⟩ := hσ
  rw [toSSAdversary_run] at hout
  cases hout
  exact layers_admissible S ρ encR hS hP (apply_mem_support_of_mem_support_pmfIID _ hks)
    (apply_mem_support_of_mem_support_pmfIID _ hωs) _ (hA r hr)

/-! ### Semantic security with all keys but one revealed -/

/-- **The nested cipher with all keys but one revealed, as a public-key scheme.** For a private-key
scheme `S` whose ciphertexts are messages and an index `d`, key generation draws `t` independent
keys `ks` from `Gen` and publishes all of them but the `d`-th (`reveal ks d`, with `none` at
`d`); encryption of `m` under a public key `pk` draws a fresh key `k ← Gen` and encrypts `m` with
the nested cipher `nested S t` under the keys of `pk`, with `k` wherever `pk` has `none`;
decryption always fails. In its semantic-security experiments the adversary receives all keys
but the `d`-th and one nested encryption under keys whose `d`-th entry it never sees, so
`SemanticallySecure (revealedPKE S t d)` is semantic security of the nested cipher against an
adversary that knows all keys but the `d`-th.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.4; O. Goldreich, *Foundations of Cryptography, Vol. II: Basic Applications*, Cambridge
University Press, 2004, Section 5.2. -/
noncomputable def revealedPKE (S : SymmEncScheme M K M) (t : ℕ) (d : Fin t) :
    PKEScheme M (Fin t → Option K) Unit M where
  gen := (pmfIID S.gen t).map fun ks => (reveal ks d, ())
  enc pk m := S.gen.bind fun k => (nested S t).enc (fun j => (pk j).getD k) m
  dec _ _ := none

-- Filling the hole of `reveal ks d` with `k` replaces the `d`-th key by `k`.
theorem getD_reveal {t : ℕ} (ks : Fin t → K) (d : Fin t) (k : K) :
    (fun j => (reveal ks d j).getD k) = Function.update ks d k := by
  funext j
  by_cases hj : j = d
  · subst hj
    simp [reveal]
  · simp [reveal, hj]

-- The nested adversary that runs a distinguisher `D` on the fixed pair `(m₀, m₁)` with the fixed
-- hidden index `d`.
def distAdversary {t : ℕ} (coins : PMF R) (D : (Fin t → Option K) → M → R → Bool) (m₀ m₁ : M)
    (d : Fin t) : NestedAdversary M K R t where
  coins := coins
  choose _ := ((m₀, m₁), d)
  guess r pk c := D pk c r

-- The indistinguishability experiment of `revealedPKE S t d` is the nested experiment of the
-- adversary that runs the distinguisher.
theorem indExp_revealedPKE (S : SymmEncScheme M K M) {t : ℕ} (d : Fin t) (coins : PMF R)
    (D : (Fin t → Option K) → M → R → Bool) (m₀ m₁ : M) (b : Bool) :
    indExp (revealedPKE S t d) coins D (pick (m₀, m₁) b) =
      nestedExp S (distAdversary coins D m₀ m₁ d) b := by
  simp only [indExp, revealedPKE, nestedExp, distAdversary, PMF.bind_map, Function.comp_def,
    getD_reveal, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  let F : (Fin t → K) → PMF Bool := fun ks =>
    ((nested S t).enc ks (pick (m₀, m₁) b)).map fun c => D (reveal ks d) c r
  calc ((pmfIID S.gen t).bind fun a => S.gen.bind fun a₁ =>
        ((nested S t).enc (Function.update a d a₁) (pick (m₀, m₁) b)).map
          fun c => D (reveal a d) c r)
      = (pmfIID S.gen t).bind fun a => S.gen.bind fun a₁ => F (Function.update a d a₁) := by
        refine congrArg _ (funext fun a => congrArg _ (funext fun a₁ => ?_))
        simp only [F, reveal_congr (ks := Function.update a d a₁) (ks' := a)
          fun j hj => Function.update_of_ne hj _ _]
    _ = ((pmfIID S.gen t).bind fun a => S.gen.map fun a₁ => Function.update a d a₁).bind F := by
        rw [PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def]
    _ = _ := by
        rw [pmfIID_bind_map_update]
        rfl

-- One-time semantic security of `S` with error `ε` for the equal-length rule gives semantic
-- security with error `ε` of `revealedPKE S t d`, through indistinguishability of encryptions.
theorem semanticallySecure_revealedPKE [Nonempty M] (S : SymmEncScheme M K M) (ρ : PMF Rnd)
    (encR : K → M → Rnd → M) (hS : ∀ k m, S.enc k m = ρ.map (encR k m)) (len : M → ℕ)
    (hP : PreservesAdmissible S fun m₀ m₁ => len m₀ = len m₁) {ε : ℝ} (hε : 0 ≤ ε) {t : ℕ}
    (d : Fin t) (coins : PMF R)
    (hSec : ∀ B : CPAAdversary M M (R × (Fin t → K) × (Fin t → Rnd)), B.QueryBounded 0 →
      SubmitsAdmissible (fun m₀ m₁ => len m₀ = len m₁) B →
        advantage (cpaExp S B false) (cpaExp S B true) ≤ ε)
    (H T : Type*) [DecidableEq T] : SemanticallySecure (revealedPKE S t d) len coins H T ε := by
  classical
  let dummy : ℕ → M := fun n => if h : ∃ x, len x = n then h.choose else Classical.arbitrary M
  have hdummy : ∀ x, len (dummy (len x)) = len x := fun x => by
    have h : ∃ y, len y = len x := ⟨x, rfl⟩
    simp only [dummy, h, ↓reduceDIte]
    exact h.choose_spec
  refine semanticallySecure_of_indSecure _ hε dummy hdummy ?_ H T
  intro D m m' hlen
  have e₀ := indExp_revealedPKE S d coins D m m' false
  have e₁ := indExp_revealedPKE S d coins D m m' true
  simp only [pick_false, pick_true] at e₀ e₁
  rw [indAdvantage, e₀, e₁, advantage_nestedExp_eq S ρ encR hS]
  exact hSec _ (toSSAdversary_queryBounded _ _ _ _)
    (toSSAdversary_submitsAdmissible S ρ encR hS hP _ fun _ _ => hlen)

end Nested

/-! ### Admissibility preservation is needed -/

section Counterexample

-- The message space `Bool × Bool`: a message `(x, y)` has length `2` if `x` holds and `1`
-- otherwise.
def swapLen (m : Bool × Bool) : ℕ := if m.1 then 2 else 1

-- The cipher `(x, y) ↦ (y ⊕ k, x)` with a uniform one-bit key `k`.
noncomputable def swapPad : SymmEncScheme (Bool × Bool) Bool (Bool × Bool) where
  gen := fairCoin
  enc k m := PMF.pure (xor m.2 k, m.1)
  dec k c := some (c.2, xor c.1 k)

theorem swapPad_correct : swapPad.Correct := by
  intro k _ m c hc
  simp only [swapPad, PMF.mem_support_pure_iff] at hc
  subst hc
  simp [swapPad]

theorem fairCoin_map_xor (y : Bool) : fairCoin.map (fun k => xor y k) = fairCoin := by
  ext b
  cases y <;> cases b <;>
    simp [fairCoin, PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]

-- Two messages of equal length have the same ciphertext law under `swapPad`.
theorem swapPad_laws {m₀ m₁ : Bool × Bool} (h : swapLen m₀ = swapLen m₁) :
    (swapPad.gen.bind fun k => swapPad.enc k m₀) = swapPad.gen.bind fun k => swapPad.enc k m₁ := by
  have h1 : m₀.1 = m₁.1 := by
    cases hx : m₀.1 <;> cases hy : m₁.1 <;> simp_all [swapLen]
  have key : ∀ m : Bool × Bool, (swapPad.gen.bind fun k => swapPad.enc k m) =
      fairCoin.map fun k => (k, m.1) := fun m => by
    conv_rhs => rw [← fairCoin_map_xor m.2]
    rw [PMF.map_comp]
    rfl
  rw [key, key, h1]

-- Every zero-query adversary that submits pairs of equal length has advantage `0` against
-- `swapPad`.
theorem advantage_swapPad_eq_zero {R : Type*}
    (B : CPAAdversary (Bool × Bool) (Bool × Bool) R) (hB : B.QueryBounded 0)
    (hAdm : SubmitsAdmissible (fun m₀ m₁ => swapLen m₀ = swapLen m₁) B) :
    advantage (cpaExp swapPad B false) (cpaExp swapPad B true) = 0 := by
  have h := cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero
    swapPad B (fun m₀ m₁ => swapLen m₀ = swapLen m₁) hB hAdm fun _ _ hm => swapPad_laws hm
  rw [cpaAdvantage_eq] at h
  rw [advantage_comm]
  linarith [advantage_nonneg (cpaExp swapPad B true) (cpaExp swapPad B false)]

-- Under the key `0`, the messages `(0, 0)` and `(0, 1)` of length `1` have ciphertexts of
-- lengths `1` and `2`.
theorem not_preservesAdmissible_swapPad :
    ¬ PreservesAdmissible swapPad fun m₀ m₁ => swapLen m₀ = swapLen m₁ := by
  intro h
  have hk : false ∈ swapPad.gen.support := by
    simp [swapPad, fairCoin, Cslib.Probability.PMF.uniformOfFintype]
  have := h false hk (false, false) (false, true) rfl _ (PMF.mem_support_pure_iff _ _ |>.2 rfl) _
    (PMF.mem_support_pure_iff _ _ |>.2 rfl)
  simp [swapLen] at this

-- The adversary against the two-layer nesting of `swapPad` that submits `(0, 0)` and `(0, 1)`,
-- both of length `1`, hides the outer key, and outputs the second bit of the ciphertext plus
-- the inner key.
noncomputable def swapAttacker : NestedAdversary (Bool × Bool) Bool Unit 2 where
  coins := PMF.pure ()
  choose _ := (((false, false), (false, true)), 1)
  guess _ ks c := xor c.2 ((ks 0).getD false)

theorem swapAttacker_admissible :
    swapAttacker.Admissible fun m₀ m₁ => swapLen m₀ = swapLen m₁ := fun _ _ => rfl

-- `E(k₂, E(k₁, (0, b))) = (k₂, b ⊕ k₁)`, so `swapAttacker` always outputs the challenge bit.
theorem nestedExp_swapAttacker (b : Bool) : nestedExp swapPad swapAttacker b = PMF.pure b := by
  have hS : ∀ k m, swapPad.enc k m = (PMF.pure ()).map fun _ : Unit => (xor m.2 k, m.1) :=
    fun k m => by rw [PMF.pure_map]; rfl
  have key : ∀ (ks : Fin 2 → Bool) (x : Fin 2 → Unit),
      swapAttacker.guess () (reveal ks (swapAttacker.choose ()).2)
        (layers (fun k m _ => (xor m.2 k, m.1)) ks x (List.finRange 2)
          (pick (swapAttacker.choose ()).1 b)) = b := by
    intro ks x
    cases b <;> simp [swapAttacker, layers, List.finRange_succ, reveal]
  simp only [nestedExp,
    nested_enc_eq_map swapPad (PMF.pure ()) (fun k m _ => (xor m.2 k, m.1)) hS, PMF.map_comp,
    Function.comp_def]
  rw [show swapAttacker.coins = PMF.pure () from rfl, PMF.pure_bind]
  simp only [key]
  rw [PMF.bind_const]
  exact PMF.map_const _ _

theorem advantage_nestedExp_swapAttacker :
    advantage (nestedExp swapPad swapAttacker false) (nestedExp swapPad swapAttacker true) = 1 := by
  simp [advantage, nestedExp_swapAttacker]

end Counterexample

/-! ### The theorem -/

/-- **Nested encryption is secure when all but one key is revealed** (Boneh and Shoup,
Theorem 2.12 and Exercise 2.15, with admissibility preservation as a hypothesis). Let `S` be a
private-key scheme whose ciphertexts are messages, with any key distribution and encryption
`Enc_k(m) = encR k m ω` for `ω ← ρ` (explicit encryption randomness; a deterministic cipher is the
case of a one-point `ρ`), and let `nested S t` be its `t`-fold nesting
`E_t((k₁, …, k_t), m) = E(k_t, ⋯ E(k₁, m))` with independent keys from `Gen`. A nested adversary
chooses two challenge messages and the index `d` of the one key it is not given, and receives an
encryption of one of the messages together with all the other keys (`nestedExp`); it chooses
only `Adm` pairs if it does so at every coin value in the support (`NestedAdversary.Admissible`),
and a zero-query adversary in the one-time game submits only `Adm` pairs if it does so at every
coin value in the support (`SubmitsAdmissible`).

1. For every nested adversary `A`, the adversary `A.toSSAdversary` makes no encryption query, so
   it plays the one-time semantic-security game (Attack Game 2.1), and `A`'s advantage
   `|Pr[W₀] - Pr[W₁]|` in the nested game equals the advantage of `A.toSSAdversary` against `S`.
   If `S` preserves a predicate `Adm` on challenge pairs (`PreservesAdmissible`) and `A` chooses
   only `Adm` pairs, `A.toSSAdversary` submits only `Adm` pairs.
2. Hence, if `S` preserves `Adm` and every zero-query adversary that submits only `Adm` pairs has
   advantage at most `ε` against `S` (one-time semantic security with error `ε`), every nested
   adversary that chooses only `Adm` pairs has advantage at most `ε`, for every number `t` of
   layers and whichever key it leaves hidden.
3. For the equal-length rule `len m₀ = len m₁` of a length function `len` on a nonempty message
   type, under the hypotheses of 2 the nested cipher with all keys but the `d`-th revealed
   (`revealedPKE S t d`) is semantically secure with error `ε` (`SemanticallySecure`, for every
   coin distribution, information type and target type), for every `t` and `d`.
4. A scheme all of whose ciphertexts of a message `m` under a key in the support of `Gen` have
   length `ℓ (len m)` preserves the equal-length rule.
5. Admissibility preservation cannot be dropped. The cipher `swapPad` on `Bool × Bool`, which maps
   `(x, y)` to `(y ⊕ k, x)` under a uniform key bit `k`, with length `2` for the messages `(1, y)`
   and `1` for the messages `(0, y)`, is correct, and every zero-query adversary that submits
   pairs of equal length has advantage `0` against it; but it does not preserve the equal-length
   rule, and the nested adversary `swapAttacker` against its two-layer nesting, which submits the
   pair `(0, 0)`, `(0, 1)` of equal length, is given the inner key, and outputs the second bit of
   the ciphertext plus that key, has advantage `1`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.2.2 (Attack Game 2.1), §2.4 (Theorem 2.12) and Exercise 2.15. -/
theorem nestedEncryption_secure :
    (∀ {M : Type v} {K Rnd R : Type u} (S : SymmEncScheme M K M) (ρ : PMF Rnd)
        (encR : K → M → Rnd → M), (∀ k m, S.enc k m = ρ.map (encR k m)) →
      ∀ {t : ℕ} (A : NestedAdversary M K R t),
        (A.toSSAdversary S.gen ρ encR).QueryBounded 0 ∧
        advantage (nestedExp S A false) (nestedExp S A true) =
          advantage (cpaExp S (A.toSSAdversary S.gen ρ encR) false)
            (cpaExp S (A.toSSAdversary S.gen ρ encR) true) ∧
        ∀ Adm : M → M → Prop, PreservesAdmissible S Adm → A.Admissible Adm →
          SubmitsAdmissible Adm (A.toSSAdversary S.gen ρ encR)) ∧
    (∀ {M : Type v} {K Rnd : Type u} (S : SymmEncScheme M K M) (ρ : PMF Rnd)
        (encR : K → M → Rnd → M), (∀ k m, S.enc k m = ρ.map (encR k m)) →
      ∀ Adm : M → M → Prop, PreservesAdmissible S Adm → ∀ ε : ℝ,
        (∀ {R' : Type u} (B : CPAAdversary M M R'), B.QueryBounded 0 → SubmitsAdmissible Adm B →
          advantage (cpaExp S B false) (cpaExp S B true) ≤ ε) →
        ∀ {t : ℕ} {R : Type u} (A : NestedAdversary M K R t), A.Admissible Adm →
          advantage (nestedExp S A false) (nestedExp S A true) ≤ ε) ∧
    (∀ {M : Type v} {K Rnd : Type u} [Nonempty M] (S : SymmEncScheme M K M) (ρ : PMF Rnd)
        (encR : K → M → Rnd → M), (∀ k m, S.enc k m = ρ.map (encR k m)) → ∀ len : M → ℕ,
      PreservesAdmissible S (fun m₀ m₁ => len m₀ = len m₁) → ∀ ε : ℝ,
        (∀ {R' : Type u} (B : CPAAdversary M M R'), B.QueryBounded 0 →
          SubmitsAdmissible (fun m₀ m₁ => len m₀ = len m₁) B →
            advantage (cpaExp S B false) (cpaExp S B true) ≤ ε) →
        ∀ (t : ℕ) (d : Fin t) {R : Type u} (coins : PMF R) (H : Type w) (T : Type w')
          [DecidableEq T], SemanticallySecure (revealedPKE S t d) len coins H T ε) ∧
    (∀ {M : Type v} {K : Type u} (S : SymmEncScheme M K M) (len : M → ℕ) (ℓ : ℕ → ℕ),
      (∀ k ∈ S.gen.support, ∀ m, ∀ c ∈ (S.enc k m).support, len c = ℓ (len m)) →
        PreservesAdmissible S fun m₀ m₁ => len m₀ = len m₁) ∧
    (swapPad.Correct ∧
      (∀ {R : Type u} (B : CPAAdversary (Bool × Bool) (Bool × Bool) R), B.QueryBounded 0 →
        SubmitsAdmissible (fun m₀ m₁ => swapLen m₀ = swapLen m₁) B →
          advantage (cpaExp swapPad B false) (cpaExp swapPad B true) = 0) ∧
      ¬ PreservesAdmissible swapPad (fun m₀ m₁ => swapLen m₀ = swapLen m₁) ∧
      swapAttacker.Admissible (fun m₀ m₁ => swapLen m₀ = swapLen m₁) ∧
      advantage (nestedExp swapPad swapAttacker false) (nestedExp swapPad swapAttacker true) =
        1) := by
  refine ⟨?_, ?_, ?_, ?_, swapPad_correct, fun B hB hAdm => advantage_swapPad_eq_zero B hB hAdm,
    not_preservesAdmissible_swapPad, swapAttacker_admissible, advantage_nestedExp_swapAttacker⟩
  · intro M K Rnd R S ρ encR hS t A
    exact ⟨toSSAdversary_queryBounded A S.gen ρ encR, advantage_nestedExp_eq S ρ encR hS A,
      fun Adm hP hA => toSSAdversary_submitsAdmissible S ρ encR hS hP A hA⟩
  · intro M K Rnd S ρ encR hS Adm hP ε hSec t R A hA
    rw [advantage_nestedExp_eq S ρ encR hS]
    exact hSec _ (toSSAdversary_queryBounded A S.gen ρ encR)
      (toSSAdversary_submitsAdmissible S ρ encR hS hP A hA)
  · intro M K Rnd _ S ρ encR hS len hP ε hSec t d R coins H T _
    have hε : 0 ≤ ε := by
      let m : M := Classical.arbitrary M
      let B₀ : CPAAdversary M M PUnit.{u + 1} :=
        ⟨PMF.pure PUnit.unit, fun _ => OracleComp.done ((m, m), fun _ => OracleComp.done true)⟩
      have h := hSec B₀ (fun _ _ => trivial) fun _ _ out hout => by cases hout; rfl
      exact (advantage_nonneg _ _).trans h
    exact semanticallySecure_revealedPKE S ρ encR hS len hP hε d coins
      (fun B hB hAdm => hSec B hB hAdm) H T
  · intro M K S len ℓ hℓ k hk m₀ m₁ h c₀ hc₀ c₁ hc₁
    rw [hℓ k hk m₀ c₀ hc₀, hℓ k hk m₁ c₁ hc₁, show len m₀ = len m₁ from h]

end Cslib.Crypto.SymmetricKey.NestedEncryption
