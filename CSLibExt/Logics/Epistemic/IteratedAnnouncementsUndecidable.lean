/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Epistemic.CounterMachineAnnouncements
public import CSLibExt.TheoryOfComputation.CounterMachineHalting
import Mathlib.Tactic

/-!
# Model checking iterated public announcements over a regular Kripke structure is undecidable

Some regular Kripke structure has an undecidable model-checking problem for closed PPAL*
formulas: the complete structure on the propositions `p, c⁽⁰⁾, …, c⁽ᴷ⁻¹⁾`, for the number `K` of
registers of a counter-machine program with an undecidable halting problem. The formula of that
program on an input holds at some state exactly when the program halts on the input, and it is a
computable function of the input. This is Theorem 4.5(2) of Stan and Lin.

## Main definitions

* `Formula.encodeF`, `Formula.decodeF`: a bijection between PPAL* formulas over a finite nonempty
  set of propositions and the natural numbers, by which machines read formulas
  (`Formula.instDenumerable`, and so `Primcodable`).

## Main results

* `exists_isRegular_not_tm2Decidable_satSet_nonempty`: some regular Kripke structure has an
  undecidable model-checking problem for closed PPAL* formulas.

## Implementation notes

Formulas are encoded by their connectives: `⊤` is `0`, and the formula built by the connective of
tag `t`, numbered from `0` for `∧` to `10` for `{φ!}*`, from data whose code is `m` is
`11 * m + t + 1`, the data of a connective being coded by `Nat.pair`, and the data of an atom
`pᵢ`, the proposition `p` and the agent `i`, by `|AP| * i + e(p)` for the enumeration
`e = Fintype.equivFin AP` of the propositions. Every natural number codes one formula. The
constructors are primitive recursive in all their arguments, the proposition of an atom being
fixed (`Formula.primrec₂_and` and the following lemmas), and reading a formula off its code is
arithmetic on the code, the tag of a code `n > 0` being `(n - 1) % 11` and its data
`(n - 1) / 11`, unpaired by `Nat.unpair`; this is what makes the encoding the natural one.

The undecidability is stated for closed formulas: no decidable predicate on formulas agrees on
every closed formula with "some state satisfies it". This implies that model checking is
undecidable on all formulas, and it needs no decision of closedness.

Public helpers: `Formula.codeOf`, `Formula.decodeF_encodeF`, `Formula.encodeF_decodeF`,
`Formula.primrec₂_and`, `Formula.primrec_not`, `Formula.primrec₂_ex`, `Formula.primrec_eqZero`,
`Formula.primrec₂_modZero`, `Formula.primrec_eqAdd`, `Formula.primrec_atom`,
`Formula.primrec₂_poss`, `Formula.primrec₂_announce`, `Formula.primrec_iter`,
`Formula.primrec₂_star`, `Formula.encode_eq` and `CounterEncoding.primrec_machineFormula`.

## References

* D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
  parameterized systems*, Proceedings of the 20th International Conference on Autonomous Agents
  and Multiagent Systems (AAMAS 2021), IFAAMAS, 2021, 1254–1262; arXiv:2102.04361v3,
  Theorem 4.5.
-/

@[expose] public section

namespace Cslib.Epistemic.Parameterized

open Cslib.Decidability

namespace Formula

variable {AP : Type*} [Fintype AP] [Nonempty AP]

/-! ### Encoding formulas -/

-- The code of a formula with connective of tag `t` and data of code `m`.
def codeOf (t m : ℕ) : ℕ := 11 * m + t + 1

/-- **Encoding of PPAL* formulas.** Let $AP$ be a finite nonempty type of propositions, enumerated
as $e : AP \simeq \{0, \dots, |AP| - 1\}$, and let $\langle a, b \rangle$ be Mathlib's pairing
`Nat.pair` of natural numbers, $b^2 + a$ if $a < b$ and $a^2 + a + b$ otherwise. The code of a
PPAL* formula is defined by recursion: $\top$ has code $0$, and a
formula built by the connective of tag $t$ from data of code $m$ has code $11m + t + 1$, where the
tags and the codes of the data are: $\varphi \wedge \psi$, tag $0$, $\langle \varphi, \psi \rangle$;
$\neg\varphi$, tag $1$, $\varphi$; $\exists i\, \varphi$, tag $2$, $\langle i, \varphi \rangle$;
$i = 0$, tag $3$, $i$; $i \bmod k = 0$, tag $4$, $\langle i, k \rangle$; $i = j + k$, tag $5$,
$\langle i, \langle j, k \rangle \rangle$; $p_i$, tag $6$, $|AP| \cdot i + e(p)$;
$\langle i \rangle \varphi$, tag $7$, $\langle i, \varphi \rangle$; $\{\varphi!\}\psi$, tag $8$,
$\langle \varphi, \psi \rangle$; $\{\varphi!\}^k \psi$, tag $9$,
$\langle k, \langle \varphi, \psi \rangle \rangle$; and $\{\varphi!\}^* \psi$, tag $10$,
$\langle \varphi, \psi \rangle$, each formula among the data standing for its code.

Source: introduced here, for the formulas of D. Stan and A. W. Lin, *Regular model checking
approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262,
Definitions 3.3 and 4.4 (numbering of arXiv:2102.04361v3, the version read), which are given
there to algorithms as input without a fixed encoding. -/
noncomputable def encodeF : Formula AP → ℕ
  | top => 0
  | and φ ψ => codeOf 0 (Nat.pair φ.encodeF ψ.encodeF)
  | not φ => codeOf 1 φ.encodeF
  | ex i φ => codeOf 2 (Nat.pair i φ.encodeF)
  | eqZero i => codeOf 3 i
  | modZero i k => codeOf 4 (Nat.pair i k)
  | eqAdd i j k => codeOf 5 (Nat.pair i (Nat.pair j k))
  | atom p i => codeOf 6 (Fintype.card AP * i + Fintype.equivFin AP p)
  | poss i φ => codeOf 7 (Nat.pair i φ.encodeF)
  | announce φ ψ => codeOf 8 (Nat.pair φ.encodeF ψ.encodeF)
  | iter k φ ψ => codeOf 9 (Nat.pair k (Nat.pair φ.encodeF ψ.encodeF))
  | star φ ψ => codeOf 10 (Nat.pair φ.encodeF ψ.encodeF)

private theorem lt_succ_of_le_div {a n : ℕ} (h : a ≤ n / 11) : a < n + 1 := by omega

/-- **Decoding of PPAL* formulas.** Let $AP$ be a finite nonempty type of propositions. The
formula of a natural number $n$ is $\top$ for $n = 0$, and for $n = 11m + t + 1$ with $t < 11$ the
formula built by the connective of tag $t$ from the data of code $m$, decoded as in the encoding
of formulas, the formulas among the data being the formulas of their codes.

Source: introduced here, for the formulas of D. Stan and A. W. Lin, *Regular model checking
approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262,
Definitions 3.3 and 4.4 (numbering of arXiv:2102.04361v3, the version read), which are given
there to algorithms as input without a fixed encoding. -/
noncomputable def decodeF : ℕ → Formula AP
  | 0 => top
  | n + 1 =>
    match n % 11 with
    | 0 => and (decodeF (n / 11).unpair.1) (decodeF (n / 11).unpair.2)
    | 1 => not (decodeF (n / 11))
    | 2 => ex (n / 11).unpair.1 (decodeF (n / 11).unpair.2)
    | 3 => eqZero (n / 11)
    | 4 => modZero (n / 11).unpair.1 (n / 11).unpair.2
    | 5 => eqAdd (n / 11).unpair.1 (n / 11).unpair.2.unpair.1 (n / 11).unpair.2.unpair.2
    | 6 => atom ((Fintype.equivFin AP).symm
        ⟨n / 11 % Fintype.card AP, Nat.mod_lt _ Fintype.card_pos⟩) (n / 11 / Fintype.card AP)
    | 7 => poss (n / 11).unpair.1 (decodeF (n / 11).unpair.2)
    | 8 => announce (decodeF (n / 11).unpair.1) (decodeF (n / 11).unpair.2)
    | 9 => iter (n / 11).unpair.1 (decodeF (n / 11).unpair.2.unpair.1)
        (decodeF (n / 11).unpair.2.unpair.2)
    | _ => star (decodeF (n / 11).unpair.1) (decodeF (n / 11).unpair.2)
termination_by n => n
decreasing_by
  all_goals
    first
    | exact lt_succ_of_le_div (le_refl _)
    | exact lt_succ_of_le_div (Nat.unpair_left_le _)
    | exact lt_succ_of_le_div (Nat.unpair_right_le _)
    | exact lt_succ_of_le_div ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact lt_succ_of_le_div ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

private theorem decodeF_codeOf (t m : ℕ) :
    decodeF (AP := AP) (codeOf t m) = decodeF (AP := AP) (11 * m + t + 1) := rfl

-- Decoding a formula's code gives the formula back.
theorem decodeF_encodeF : ∀ φ : Formula AP, decodeF φ.encodeF = φ := by
  have hmod : ∀ t m, t < 11 → (11 * m + t) % 11 = t := fun t m ht ↦ by omega
  have hdiv : ∀ t m, t < 11 → (11 * m + t) / 11 = m := fun t m ht ↦ by omega
  have hmod0 : ∀ m, 11 * m % 11 = 0 := fun m ↦ by omega
  have hdiv0 : ∀ m, 11 * m / 11 = m := fun m ↦ by omega
  intro φ
  induction φ with
  | top => simp [encodeF, decodeF]
  | and φ ψ ihφ ihψ =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod0, hdiv0, ihφ, ihψ]
  | not φ ih =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv, ih]
  | ex i φ ih =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv, ih]
  | eqZero i =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv]
  | modZero i k =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv]
  | eqAdd i j k =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv]
  | atom p i =>
    rw [encodeF, decodeF_codeOf, decodeF]
    have hc := Fintype.card_pos (α := AP)
    have hlt := (Fintype.equivFin AP p).isLt
    have h1 : (Fintype.card AP * i + Fintype.equivFin AP p) % Fintype.card AP =
        Fintype.equivFin AP p := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have h2 : (Fintype.card AP * i + Fintype.equivFin AP p) / Fintype.card AP = i := by
      rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hlt, Nat.add_zero]
    simp [hmod, hdiv, h1, h2]
  | poss i φ ih =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv, ih]
  | announce φ ψ ihφ ihψ =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv, ihφ, ihψ]
  | iter k φ ψ ihφ ihψ =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv, ihφ, ihψ]
  | star φ ψ ihφ ihψ =>
    rw [encodeF, decodeF_codeOf, decodeF]
    simp [hmod, hdiv, ihφ, ihψ]

-- Every natural number is the code of the formula it decodes to.
theorem encodeF_decodeF : ∀ n : ℕ, (decodeF (AP := AP) n).encodeF = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [decodeF, encodeF]
    have hle : ∀ a, a ≤ n / 11 → a < n + 1 := fun a h ↦ lt_succ_of_le_div h
    have hu1 := Nat.unpair_left_le (n / 11)
    have hu2 := Nat.unpair_right_le (n / 11)
    have hu3 := (Nat.unpair_left_le (n / 11).unpair.2).trans hu2
    have hu4 := (Nat.unpair_right_le (n / 11).unpair.2).trans hu2
    have hdm : 11 * (n / 11) + n % 11 + 1 = n + 1 := by omega
    rw [decodeF]
    split
    · next h =>
      simp only [encodeF, codeOf, ih _ (hle _ hu1), ih _ (hle _ hu2), Nat.pair_unpair]
      omega
    · next h =>
      simp only [encodeF, codeOf, ih _ (hle _ le_rfl)]
      omega
    · next h =>
      simp only [encodeF, codeOf, ih _ (hle _ hu2), Nat.pair_unpair]
      omega
    · next h =>
      simp only [encodeF, codeOf]
      omega
    · next h =>
      simp only [encodeF, codeOf, Nat.pair_unpair]
      omega
    · next h =>
      simp only [encodeF, codeOf, Nat.pair_unpair]
      omega
    · next h =>
      simp only [encodeF, codeOf, Equiv.apply_symm_apply]
      have := Nat.div_add_mod (n / 11) (Fintype.card AP)
      omega
    · next h =>
      simp only [encodeF, codeOf, ih _ (hle _ hu2), Nat.pair_unpair]
      omega
    · next h =>
      simp only [encodeF, codeOf, ih _ (hle _ hu1), ih _ (hle _ hu2), Nat.pair_unpair]
      omega
    · next h =>
      simp only [encodeF, codeOf, ih _ (hle _ hu3), ih _ (hle _ hu4), Nat.pair_unpair]
      omega
    · next x h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      simp only [imp_false] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp only [encodeF, codeOf, ih _ (hle _ hu1), ih _ (hle _ hu2), Nat.pair_unpair]
      omega

/-- **PPAL* formulas are enumerated by the natural numbers.** Over a finite nonempty type of
propositions, the encoding of PPAL* formulas is a bijection with $\mathbb{N}$, whose inverse is
the decoding; machines read formulas through it.

Source: introduced here, for the formulas of D. Stan and A. W. Lin, *Regular model checking
approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262,
Definitions 3.3 and 4.4 (numbering of arXiv:2102.04361v3, the version read), which are given
there to algorithms as input without a fixed encoding. -/
noncomputable instance instDenumerable : Denumerable (Formula AP) :=
  Denumerable.mk' ⟨encodeF, decodeF, decodeF_encodeF, encodeF_decodeF⟩

-- The encoding of formulas is `encodeF`.
theorem encode_eq (φ : Formula AP) : Encodable.encode φ = φ.encodeF := rfl

/-! ### The constructors are primitive recursive -/

private theorem primrec_codeOf {α : Type*} [Primcodable α] (t : ℕ) {f : α → ℕ}
    (hf : Primrec f) : Primrec fun a ↦ codeOf t (f a) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) hf)
    (Primrec.const t)) (Primrec.const 1)

-- `∧` is primitive recursive.
theorem primrec₂_and : Primrec₂ (and : Formula AP → Formula AP → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 0 (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))

-- `¬` is primitive recursive.
theorem primrec_not : Primrec (not : Formula AP → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 1 Primrec.encode)

-- `∃ i` is primitive recursive.
theorem primrec₂_ex : Primrec₂ (ex : ℕ → Formula AP → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 2 (Primrec₂.natPair.comp Primrec.fst
    (Primrec.encode.comp Primrec.snd)))

-- `i = 0` is primitive recursive in `i`.
theorem primrec_eqZero : Primrec (eqZero : ℕ → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 3 Primrec.id)

-- `i % k = 0` is primitive recursive.
theorem primrec₂_modZero : Primrec₂ (modZero : ℕ → ℕ → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 4 Primrec₂.natPair)

-- `i = j + k` is primitive recursive.
theorem primrec_eqAdd : Primrec fun p : ℕ × ℕ × ℕ ↦ (eqAdd p.1 p.2.1 p.2.2 : Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 5 (Primrec₂.natPair.comp Primrec.fst
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

-- `pᵢ` is primitive recursive in `i`.
theorem primrec_atom (p : AP) : Primrec (atom p : ℕ → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 6 (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const (Fintype.card AP)) Primrec.id)
    (Primrec.const ((Fintype.equivFin AP p : ℕ)))))

-- `⟨i⟩` is primitive recursive.
theorem primrec₂_poss : Primrec₂ (poss : ℕ → Formula AP → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 7 (Primrec₂.natPair.comp Primrec.fst
    (Primrec.encode.comp Primrec.snd)))

-- `{φ!}ψ` is primitive recursive.
theorem primrec₂_announce : Primrec₂ (announce : Formula AP → Formula AP → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 8 (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))

-- `{φ!}ᵏ ψ` is primitive recursive.
theorem primrec_iter :
    Primrec fun p : ℕ × Formula AP × Formula AP ↦ iter p.1 p.2.1 p.2.2 :=
  Primrec.encode_iff.1 (primrec_codeOf 9 (Primrec₂.natPair.comp Primrec.fst
    (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))))

-- `{φ!}* ψ` is primitive recursive.
theorem primrec₂_star : Primrec₂ (star : Formula AP → Formula AP → Formula AP) :=
  Primrec.encode_iff.1 (primrec_codeOf 10 (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))

end Formula

namespace CounterEncoding

-- The formula of a program on an input is a primitive recursive function of the input.
theorem primrec_machineFormula {K : ℕ} [NeZero K] (prog : List CounterInstr) :
    Primrec fun x ↦ machineFormula (K := K) prog x := by
  unfold machineFormula initFormula
  have hadd : Primrec fun x : ℕ ↦ (Formula.eqAdd vy vz x : Formula (Option (Fin K))) :=
    Formula.primrec_eqAdd.comp (Primrec.pair (Primrec.const vy)
      (Primrec.pair (Primrec.const vz) Primrec.id))
  exact Formula.primrec₂_and.comp (Formula.primrec₂_ex.comp (Primrec.const vz)
    (Formula.primrec₂_and.comp (Primrec.const _) (Formula.primrec₂_and.comp (Primrec.const _)
      (Formula.primrec₂_and.comp (Formula.primrec₂_ex.comp (Primrec.const vy)
        (Formula.primrec₂_and.comp hadd (Primrec.const _))) (Primrec.const _)))))
    (Primrec.const _)

end CounterEncoding

/-- **Model checking iterated public announcements over a regular Kripke structure is undecidable.**
There is a regular parameterized Kripke structure with an undecidable model-checking problem for
closed PPAL* formulas: for some $K \geq 1$, the complete structure on the propositions
$p, c^{(0)}, \dots, c^{(K-1)}$, whose states are all words over the sets of these propositions and
whose agents consider possible every state of the same length, is regular, and no predicate on
PPAL* formulas that a multi-stack Turing machine decides, formulas being given to the machine by
the encoding of PPAL* formulas, agrees on every closed formula $\varphi$ with "some state of the
structure satisfies $\varphi$".

Source: D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
parameterized systems*, AAMAS 2021, 1254–1262, Theorem 4.5(2) (numbering of arXiv:2102.04361v3,
the version read).

Source's version: some regular structure, on the three propositions $p$, $c^{(1)}$ and
$c^{(2)}$, with undecidable model checking against PPAL* formulas. -/
theorem exists_isRegular_not_tm2Decidable_satSet_nonempty :
    ∃ (K : ℕ) (_ : NeZero K), (complete (Option (Fin K))).IsRegular ∧
      ¬∃ q : Formula (Option (Fin K)) → Prop, TM2Decidable q ∧
        ∀ φ, φ.IsClosed → (q φ ↔ ((complete (Option (Fin K))).satSet φ).Nonempty) := by
  obtain ⟨prog, hprog⟩ := exists_not_tm2Decidable_dom_counterEval
  have hK0 : NeZero (CounterMachineEquivalenceWanted.regBound prog) :=
    ⟨by simp [CounterMachineEquivalenceWanted.regBound]⟩
  refine ⟨CounterMachineEquivalenceWanted.regBound prog, hK0, isRegular_complete _, ?_⟩
  rintro ⟨q, hq, hqφ⟩
  apply hprog
  have heq : (fun x : ℕ ↦ (counterEval prog [x]).Dom) =
      fun x ↦ q (CounterEncoding.machineFormula prog x) := by
    funext x
    rw [hqφ _ (CounterEncoding.isClosed_machineFormula prog x),
      CounterEncoding.satSet_machineFormula_nonempty_iff
        (fun _ h ↦ CounterMachineEquivalenceWanted.instrReg_lt h) x, counterEval_dom_iff]
  rw [heq]
  exact tm2Decidable_of_manyOneReducible
    ⟨_, (CounterEncoding.primrec_machineFormula prog).to_comp, fun _ ↦ Iff.rfl⟩ hq

end Cslib.Epistemic.Parameterized
