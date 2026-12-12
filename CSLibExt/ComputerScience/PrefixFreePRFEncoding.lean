/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Presampling
public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.SymmetricKey.PrefixFreeEncoding

/-!
# A prefix-free PRF composed with a prefix-free encoding

M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade
Construction and its Concrete Security*, FOCS 1996, pp. 514–523, Section 3.

The security notions use the supplied admissible classes of distinguisher families.
Since `OracleComp` does not model local running time, efficient query encoding is expressed
by closure of admissibility under `OracleComp.reindex`. For classes modelling efficient
adversaries, this closure is the obligation supplied by an efficiently computable encoding.
It is an explicit hypothesis, rather than an inference from a bound on oracle queries.

`HasPrefixFreeQueries` requires that no run of a distinguisher ever queries two block
sequences of which one is a proper prefix of the other. `prfSecure_prefixFreeEncoding` shows
that if `F` is secure against admissible prefix-free distinguishers and `pf` is a bounded
prefix-free encoding such that query encoding preserves admissibility, then composing them
gives a PRF against all admissible message distinguishers: a message distinguisher becomes a
prefix-free block distinguisher by translating its queries (`OracleComp.reindex`), with equal
advantage in the real world (by `OracleComp.run_reindex`) and in the random world (a uniform
random function precomposed with the injective encoding is uniform).
-/

@[expose] public section

namespace Cslib.Crypto.PrefixFreePRFEncoding

open Cslib.Crypto.Framework
open Cslib.Crypto.PRF (PRFSecure)
open Cslib.Crypto.SymmetricKey (IsBoundedPrefixFreeEncoding)

/-- Every run, for every coin value and consistent oracle, has no proper prefix between
queried block sequences. Equal queries may occur repeatedly.

Source: Bellare, Canetti and Krawczyk (FOCS 1996), Section 3. -/
def HasPrefixFreeQueries {X Y S : Type*} {ℓ : ℕ}
    (D : S → OracleComp {xs : List X // xs.length ≤ ℓ} Y Bool) : Prop :=
  ∀ s O, ∀ x ∈ (D s).queries O, ∀ y ∈ (D s).queries O,
    x.val <+: y.val → x = y

/-- The queries of a translated algorithm are the translated queries of the original
algorithm against the pulled-back oracle. -/
private theorem queries_reindex {X : Type*} {Y : Type*} {P : Type*} {Z : Type*} {α : Type*}
    (f : X → P) (g : X → Z → Y) (O : P → Z) :
    ∀ c : OracleComp X Y α,
      (OracleComp.reindex f g c).queries O =
        (c.queries fun x => g x (O (f x))).map f
  | .pure _ => rfl
  | .liftBind x k =>
      congrArg (f x :: ·) (queries_reindex f g O (k (g x (O (f x)))))

/-- Translating the queries of a distinguisher along a prefix-free encoding gives a
distinguisher with prefix-free queries: any two queried encodings with one a prefix of
the other come from equal messages. -/
private theorem hasPrefixFreeQueries_reindex {X : Type*} {M : Type*} {Y : Type*}
    {S : Type*} {ℓ : ℕ} (pf : M → {xs : List X // xs.length ≤ ℓ})
    (hpf : MathlibExt.InformationTheory.IsPrefixFree (fun m => (pf m).val))
    (D : S → OracleComp M Y Bool) :
    HasPrefixFreeQueries (fun s => OracleComp.reindex pf (fun _ y => y) (D s)) := by
  intro s O x hx y hy hpre
  rw [queries_reindex] at hx hy
  obtain ⟨m₁, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨m₂, -, rfl⟩ := List.mem_map.mp hy
  exact congrArg pf (hpf.eq_of_isPrefix hpre)

/-- A uniform random function precomposed with an injection is a uniform random function:
functions on the larger domain are equivalent to pairs of a function on the image and a
function off it, and the first component of a uniform pair is uniform. -/
private theorem uniformOfFintype_map_comp {M : Type*} {X : Type*} {Y : Type*}
    [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (pf : M → X) (hinj : Function.Injective pf) :
    (Cslib.Probability.PMF.uniformOfFintype (X → Y)).map (fun W => W ∘ pf) =
      Cslib.Probability.PMF.uniformOfFintype (M → Y) := by
  classical
  let R := {x : X // x ∈ Set.range pf}
  let C := {x : X // x ∉ Set.range pf}
  let eRange : X ≃ R ⊕ C := (Equiv.sumCompl (· ∈ Set.range pf)).symm
  let eArrow : (X → Y) ≃ ((R ⊕ C) → Y) := Equiv.arrowCongr eRange (Equiv.refl Y)
  let eSplit : ((R ⊕ C) → Y) ≃ (R → Y) × (C → Y) :=
    Equiv.sumArrowEquivProdArrow R C Y
  let eFst : (R → Y) ≃ (M → Y) :=
    Equiv.arrowCongr (Equiv.ofInjective pf hinj).symm (Equiv.refl Y)
  let E : (X → Y) ≃ (M → Y) × (C → Y) :=
    eArrow.trans (eSplit.trans (Equiv.prodCongr eFst (Equiv.refl (C → Y))))
  have hE : (fun W : X → Y => W ∘ pf) = Prod.fst ∘ E := by
    funext W m
    rfl
  rw [hE, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  have hfst := Cslib.Crypto.Framework.uniformOfFintype_map_fst
    (α := M → Y) (β := C → Y) (γ := M → Y) id
  rw [PMF.map_id] at hfst
  exact hfst

/-- A distinguisher against the composed PRF has the same advantage as the distinguisher
obtained by translating its queries along the encoding: the real worlds agree by
`OracleComp.run_reindex`, and the random worlds agree because the encoding is injective. -/
private theorem prfAdvantage_reindex {K : Type*} {X : Type*} {M : Type*} {Y : Type*}
    {S : Type*} [Fintype K] [Nonempty K] [Fintype M] [DecidableEq M] [Fintype X]
    [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype S] [Nonempty S]
    (pf : M → X) (hinj : Function.Injective pf) (F : K → X → Y)
    (D : S → OracleComp M Y Bool) :
    Cslib.Crypto.PRF.prfAdvantage (fun k m => F k (pf m)) D =
      Cslib.Crypto.PRF.prfAdvantage F
        (fun s => OracleComp.reindex pf (fun _ y => y) (D s)) := by
  have hreal : Cslib.Crypto.PRF.prfReal (fun k m => F k (pf m)) D =
      Cslib.Crypto.PRF.prfReal F
        (fun s => OracleComp.reindex pf (fun _ y => y) (D s)) := by
    change (Cslib.Probability.PMF.uniformOfFintype (K × S)).map _ = _
    congr 1
    funext ω
    exact (OracleComp.run_reindex pf (fun _ y => y) (F ω.1) (D ω.2)).symm
  have hrand : Cslib.Crypto.PRF.prfRand D =
      Cslib.Crypto.PRF.prfRand
        (fun s => OracleComp.reindex pf (fun _ y => y) (D s)) := by
    have hRHS : Cslib.Crypto.PRF.prfRand
          (fun s => OracleComp.reindex pf (fun _ y => y) (D s)) =
        (Cslib.Probability.PMF.uniformOfFintype ((X → Y) × S)).map
          fun ω => (D ω.2).run (ω.1 ∘ pf) := by
      change (Cslib.Probability.PMF.uniformOfFintype ((X → Y) × S)).map _ = _
      congr 1
      funext ω
      exact OracleComp.run_reindex pf (fun _ y => y) ω.1 (D ω.2)
    rw [hRHS]
    change (Cslib.Probability.PMF.uniformOfFintype ((M → Y) × S)).map _ = _
    simp only [Cslib.Crypto.Framework.uniformOfFintype_map_prod]
    have hkey := uniformOfFintype_map_comp (Y := Y) pf hinj
    have hbind := PMF.bind_map (Cslib.Probability.PMF.uniformOfFintype (X → Y))
      (fun W => W ∘ pf)
      (fun f => (Cslib.Probability.PMF.uniformOfFintype S).map fun s => (D s).run f)
    rw [hkey] at hbind
    exact hbind
  unfold Cslib.Crypto.PRF.prfAdvantage
  rw [hreal, hrand]

/-- **Prefix-free encoding removes the prefix-free adversary restriction.** Let `F n` be
a keyed function on block sequences of length at most `ℓ n`, secure against admissible
prefix-free distinguishers. If `pf n` is a bounded prefix-free message encoding and replacing
each query by its encoding preserves admissibility, then `F n k (pf n m)` is a PRF against
all admissible message distinguishers, with no prefix-free restriction on their queries.

The admissibility-closure hypothesis expresses the efficiency requirement in the relative
security interface of `PRFSecure`. The finite types and nonempty key, output and coin types
are required by its uniform-key and uniform-random-function experiments. Random functions
answer repeated queries consistently. The length bound may be zero.

Source: M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade
Construction and its Concrete Security*, Proceedings of the 37th Annual Symposium on
Foundations of Computer Science (FOCS 1996), IEEE, 1996, pp. 514–523, Section 3. -/
public theorem prfSecure_prefixFreeEncoding {K X M Y S : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] (ℓ : ℕ → ℕ)
    [∀ n, Fintype {xs : List (X n) // xs.length ≤ ℓ n}]
    [∀ n, DecidableEq {xs : List (X n) // xs.length ≤ ℓ n}]
    (F : (n : ℕ) → K n → {xs : List (X n) // xs.length ≤ ℓ n} → Y n)
    (pf : (n : ℕ) → M n → {xs : List (X n) // xs.length ≤ ℓ n})
    (hpf : ∀ n, IsBoundedPrefixFreeEncoding (ℓ n) (fun m => (pf n m).val))
    (AdmM : ((n : ℕ) → S n → OracleComp (M n) (Y n) Bool) → Prop)
    (AdmF : ((n : ℕ) → S n →
      OracleComp {xs : List (X n) // xs.length ≤ ℓ n} (Y n) Bool) → Prop)
    (hencode : ∀ D, AdmM D →
      AdmF (fun n s => OracleComp.reindex (pf n) (fun _ y => y) (D n s)))
    (hsec : PRFSecure F (fun D => AdmF D ∧ ∀ n, HasPrefixFreeQueries (D n))) :
    PRFSecure (fun n k m => F n k (pf n m)) AdmM := by
  have hbound : ∀ D : (n : ℕ) → S n → OracleComp (M n) (Y n) Bool, AdmM D → ∀ n,
      Cslib.Crypto.PRF.prfAdvantage (fun k m => F n k (pf n m)) (D n) ≤
        Cslib.Crypto.PRF.prfAdvantage (F n)
          (fun s => OracleComp.reindex (pf n) (fun _ y => y) (D n s)) + 0 := by
    intro D _ n
    have hinj : Function.Injective (pf n) := fun a b h =>
      MathlibExt.InformationTheory.IsPrefixFree.injective (hpf n).1
        (congrArg Subtype.val h)
    rw [prfAdvantage_reindex (pf n) hinj (F n) (D n)]
    simp
  have hred : ∀ D : (n : ℕ) → S n → OracleComp (M n) (Y n) Bool, AdmM D → AdmF
      (fun n s => OracleComp.reindex (pf n) (fun _ y => y) (D n s)) ∧ ∀ n,
        HasPrefixFreeQueries
          (fun s => OracleComp.reindex (pf n) (fun _ y => y) (D n s)) := by
    intro D hD
    refine ⟨hencode D hD, fun n => ?_⟩
    exact hasPrefixFreeQueries_reindex (pf n) (hpf n).1 (D n)
  exact AsymptoticallySecure.of_reduction
    (red := fun D n s => OracleComp.reindex (pf n) (fun _ y => y) (D n s)) hred
    negligibleAdv_zero hbound hsec

end Cslib.Crypto.PrefixFreePRFEncoding

end
