/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Model
public import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Operational

/-!
# The Scott model of PCF is not fully abstract

Plotkin's PCF has the ground types `o` of truth values and `ι` of natural numbers, and its
programs are evaluated by a call-by-name reduction. Its terms are the terms `Tm` of
`CSLibExt.Languages.LambdaCalculus.PlotkinPCF` without the parallel conditional
(`Tm.IsSequential`), and `Tm.EquivA` is their operational equivalence. The standard model
`Tm.denote` interprets the ground types as flat domains and the function types as spaces of
ω-continuous maps; Plotkin's function spaces consist of the maps that preserve directed suprema,
and no identification of the two is proved here. This file states, with their proofs deferred:

* `Tm.equivA_of_denote_eq`: terms of PCF with the same denotation are operationally equivalent;
* `Tm.equivA_parallelOrTest_zero_one`: Plotkin's terms `M₀` and `M₁` (`Tm.parallelOrTest`),
  whose denotations differ (`Tm.denote_parallelOrTest_zero_ne_one`), are operationally
  equivalent;
* `Tm.not_exists_isSequential_parallelOr`: no closed term of PCF evaluates like parallel or on
  `(tt, Ω)`, `(Ω, tt)` and `(ff, ff)`, the step of Plotkin's argument for
  `Tm.equivA_parallelOrTest_zero_one` that follows the activity lemma;
* `Tm.not_forall_denote_eq_of_equivA`: the model is not fully abstract for PCF, as operational
  equivalence of terms of PCF does not imply equality of denotations; it is derived here from
  `Tm.equivA_parallelOrTest_zero_one` and `Tm.denote_parallelOrTest_zero_ne_one`;
* `Tm.equivPA_iff_denote_eq`: for PCF with the parallel conditional, operational equivalence
  (`Tm.EquivPA`) coincides with equality of denotations, the equational form of full abstraction
  (Plotkin's Theorem 4.3(2)).
-/

public section

namespace Cslib.Languages.LambdaCalculus.PlotkinPCF

open scoped CslibStlc

namespace Tm

/-- **The standard model is adequate for PCF.** Let $M$ and $N$ be terms of PCF, that is, terms
without the parallel conditional, of the same type in the same context. If $M$ and $N$ have the
same denotation in the standard model (`denote`), as maps from environments, then they are
operationally equivalent in PCF (`EquivA`): for every ground type $\sigma$, every context $C$
such that $C[M]$ and $C[N]$ are programs of PCF of type $\sigma$, and every closed term $c$ of
type $\sigma$, $\mathrm{Eval}(C[M]) = c$ if and only if $\mathrm{Eval}(C[N]) = c$. In the
standard model the function types denote spaces of ω-continuous maps, where Plotkin takes the
maps that preserve directed suprema. Contexts may contain the hole any number of times, under
any binders, with an injective renaming of the variables at each occurrence, and
$\mathrm{Eval}(P) = c$ (`EvalPA`) means that $P$ reduces to the constant $c$ in finitely many
steps.

Source: G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer
Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>,
Section 4: Theorem 4.1 and the remark after it. -/
theorem_wanted equivA_of_denote_eq {Γ : List Ty} {A : Ty} {M N : Tm Γ A}
    (hM : M.IsSequential) (hN : N.IsSequential) (h : denote M = denote N) : EquivA M N

/-- **$M_0$ and $M_1$ are operationally equivalent in PCF.** For $i = 0, 1$, let $M_i$
(`parallelOrTest i`) be Plotkin's closed term of type $(o \to o \to o) \to \iota$

$$
M_i = \lambda a.\ \mathrm{if}\ a\,\mathit{tt}\,\Omega_o
\ \mathrm{then}\ \bigl(\mathrm{if}\ a\,\Omega_o\,\mathit{tt}
\ \mathrm{then}\ (\mathrm{if}\ a\,\mathit{ff}\,\mathit{ff}\ \mathrm{then}\ \Omega_\iota
\ \mathrm{else}\ k_i)\ \mathrm{else}\ \Omega_\iota\bigr)\ \mathrm{else}\ \Omega_\iota,
$$

with the sequential conditional at $\iota$, the numeral $k_i$ and the divergent terms
$\Omega_\sigma = Y_\sigma\,(\lambda x.\,x)$. Then $M_0$ and $M_1$ are operationally equivalent in
PCF (`EquivA`): they are terms of PCF, and for every ground type $\sigma$, every context $C$ such
that $C[M_0]$ and $C[M_1]$ are programs of PCF of type $\sigma$, and every closed term $c$ of type
$\sigma$, $\mathrm{Eval}(C[M_0]) = c$ if and only if $\mathrm{Eval}(C[M_1]) = c$. Contexts may
contain the hole any number of times, under any binders, and $\mathrm{Eval}(P) = c$ (`EvalPA`)
means that $P$ reduces to the constant $c$ in finitely many steps.

Source: G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer
Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>,
Section 4: the terms $M_0, M_1$ of Fig. 5 and the activity lemma (Lemma 4.2) with the argument
that follows it. -/
theorem_wanted equivA_parallelOrTest_zero_one : EquivA (parallelOrTest 0) (parallelOrTest 1)

/-- **No term of PCF evaluates like parallel or.** There is no closed term $F$ of PCF, that is,
without the parallel conditional, of type $o \to o \to o$ such that the programs
$F\,\mathit{tt}\,\Omega_o$ and $F\,\Omega_o\,\mathit{tt}$ both evaluate to $\mathit{tt}$ and the
program $F\,\mathit{ff}\,\mathit{ff}$ evaluates to $\mathit{ff}$. Here
$\Omega_o = Y_o\,(\lambda x.\,x)$ (`omega`) is the divergent term of type $o$, and a program $P$
evaluates to a constant $c$ (`EvalPA`) when $P$ reduces to $c$ in finitely many steps.

Source: G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer
Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>,
Section 4: the activity lemma (Lemma 4.2) with the argument that follows it. -/
theorem_wanted not_exists_isSequential_parallelOr :
    ¬ ∃ F : Tm [] (Ty.o ⇒ Ty.o ⇒ Ty.o), F.IsSequential ∧
      EvalPA (.app (.app F .tt) (omega Ty.o)) .tt ∧
      EvalPA (.app (.app F (omega Ty.o)) .tt) .tt ∧ EvalPA (.app (.app F .ff) .ff) .ff

/-- **The standard model is not fully abstract for PCF.** It is not the case that any two terms
$M$ and $N$ of the same type in the same context that are operationally equivalent in PCF
(`EquivA`, which holds only between terms of PCF, that is, terms without the parallel
conditional) have the same denotation in the standard model (`denote`), as maps from
environments. In the standard model the function types denote spaces of ω-continuous maps, where
Plotkin takes the maps that preserve directed suprema.

Source: G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer
Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>,
Section 4: Theorem 4.1, the terms $M_0, M_1$ of Fig. 5, the function $V$ of Table 1, and the
activity lemma (Lemma 4.2) with the argument that follows it. -/
theorem_wanted not_forall_denote_eq_of_equivA :
    ¬ ∀ (Γ : List Ty) (A : Ty) (M N : Tm Γ A), EquivA M N → denote M = denote N := fun h =>
  denote_parallelOrTest_zero_ne_one (h _ _ _ _ ❰equivA_parallelOrTest_zero_one❱)

/-- **Operational equivalence is denotational equality in PCF with the parallel conditional.**
Let $M$ and $N$ be terms of the same type in the same context of PCF extended by the parallel
conditionals at the ground types (the terms `Tm`, Plotkin's language $\mathcal{L}_{PA}$). Then
$M \simeq_{PA} N$ (`EquivPA`) if and only if $M$ and $N$ have the same denotation in the standard
model (`denote`), as maps from environments. Here $M \simeq_{PA} N$ means that
$M \sqsubseteq_{PA} N$ and $N \sqsubseteq_{PA} M$, where $M \sqsubseteq_{PA} N$ (`ApproxPA`)
holds when, for every ground type $\sigma$, every context $C$ of this language such that $C[M]$
and $C[N]$ are closed terms of type $\sigma$, and every closed term $c$ of type $\sigma$,
$\mathrm{Eval}_{PA}(C[M]) = c$ implies $\mathrm{Eval}_{PA}(C[N]) = c$, with
$\mathrm{Eval}_{PA}(P) = c$ (`EvalPA`) when $P$ reduces to the constant $c$ in finitely many
steps. Contexts may contain the hole any number of times, under any binders, with an injective
renaming of the variables at each occurrence. In the standard model the function types denote
spaces of ω-continuous maps, where Plotkin takes the maps that preserve directed suprema. This is
full abstraction in its equational form: Plotkin defines full abstraction by the preorders,
Theorem 4.3(1), which is not part of this statement.

Source: G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer
Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>,
Section 4: Theorem 4.3(2). -/
theorem_wanted equivPA_iff_denote_eq {Γ : List Ty} {A : Ty} {M N : Tm Γ A} :
    EquivPA M N ↔ denote M = denote N

end Tm

end Cslib.Languages.LambdaCalculus.PlotkinPCF
