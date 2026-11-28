# Sets of random strings are hard for EXP and PSPACE

Sets of resource-bounded random strings are powerful oracles: $\mathrm{EXP}=\mathrm{NP}^{R_{\mathrm{Kt}}}$, $\mathrm{PSPACE}=\mathrm{ZPP}^{R_{\mathrm{KS}}}\subseteq\mathrm{P}^{R_K}$, and $R_{\mathrm{Kt}}$ and $R_{\mathrm{KS}}$ are complete for EXP and PSPACE under P/poly truth-table reductions.

Let $\mathrm{KS}(x)=\min\{|d|+s : U(d)=x \text{ in space at most } s\}$, where $U$, here and in $\mathrm{KT}^A$, is the fixed efficient universal machine of the [KT page](kt-complexity-and-mktp.md), which simulates with logarithmic time and linear space overhead. For a measure $\mu\in\{K,\mathrm{Kt},\mathrm{KS},\mathrm{KT}\}$ let $R_\mu=\{x : \mu(x)\ge|x|/2\}$ (any threshold $|x|^{\varepsilon}$, $0<\varepsilon<1$, works). A language $A$ is *PSPACE-robust* if $\mathrm{PSPACE}^A=\mathrm{P}^A$.

**Theorem (Allender–Buhrman–Koucký–van Melkebeek–Ronneburger).**

1. If $A$ is PSPACE-robust and $L$ has polynomial density with $\mathrm{KT}^A(x)>|x|^{\gamma}$ for all $x\in L$ and some constant $0<\gamma<1$, then $A\le^{\mathrm{P/poly}}_{tt}L$.
2. $R_{\mathrm{Kt}}$ is complete for EXP and $R_{\mathrm{KS}}$ is complete for PSPACE under $\le^{\mathrm{P/poly}}_{tt}$ reductions.
3. Every recursively enumerable set is $\le^{\mathrm{P/poly}}_{tt}$-reducible to $R_K$.
4. $\mathrm{EXP}=\mathrm{NP}^{R_{\mathrm{Kt}}}$, $\mathrm{PSPACE}=\mathrm{ZPP}^{R_{\mathrm{KS}}}$, and $\mathrm{PSPACE}\subseteq\mathrm{P}^{R_K}$.

The hardness statements hold for every dense set containing no strings of low complexity in the respective measure. In contrast, $R_{\mathrm{KS}}$ is not hard for PSPACE under logspace Turing reductions, so the reductions above cannot be made that weak.

## Expansion

The proofs use relativizing hardness-versus-randomness constructions in the contrapositive. A generator built from a complete function $f$ (Babai–Fortnow–Nisan–Wigderson and Klivans–van Melkebeek, or Impagliazzo–Wigderson) has outputs of low $\mathrm{KT}^A$ complexity, so a dense set of random strings distinguishes it from uniform; the reconstruction procedure then yields small oracle circuits for $f$. For the uniform PSPACE result, the proof uses the Trevisan–Vadhan PSPACE-hard problem in $\mathrm{DSPACE}(n)$ that is random and downward self-reducible together with the uniform derandomization of Impagliazzo and Wigderson (journal Theorems 34 and 29, used to prove Theorem 33). The uniform EXP result $\mathrm{EXP}=\mathrm{NP}^{R_{\mathrm{Kt}}}$ goes instead through journal Theorem 37 (if $\mathrm{EXP}\subseteq\mathrm{P}^L/\mathrm{poly}$ then $\mathrm{EXP}\subseteq\mathrm{MA}^L$, from Babai–Fortnow–Nisan–Wigderson via two-prover interactive proofs of Babai–Fortnow–Lund). These arguments do not relativize.


Known unstated proof prerequisites needed before this node is ready for formalization:

- Trevisan–Vadhan PSPACE-hard problem in $\mathrm{DSPACE}(n)$ with random and downward self-reducibility (journal Theorem 34, used to prove Theorem 33)
- Impagliazzo–Wigderson (2001) uniform derandomization (journal Theorem 29, used to prove Theorem 33)
- Babai–Fortnow–Nisan–Wigderson / Babai–Fortnow–Lund collapse from $\mathrm{EXP} \subseteq \mathrm{P}^L/\mathrm{poly}$ to $\mathrm{EXP} \subseteq \mathrm{MA}^L$ (journal Theorem 37)
- Symmetry of information for Kolmogorov complexity, $K(zy)\ge K(z)+K(y\mid z)-O(\log|zy|)$ (Li–Vitányi, Section 2.8, used in the proof of Lemma 23 of the ECCC edition, which gives $\mathrm{PSPACE}\subseteq\mathrm{P}^{R_K}$)
- Babai–Fortnow–Nisan–Wigderson and Klivans–van Melkebeek: if a set $T$ distinguishes $G^{\mathrm{BFNW}}_f$ from uniform, then polynomial-size circuits with oracle $T$ compute $f$ and query $T$ non-adaptively (journal Theorem 28, Theorem 17 of the ECCC edition, used to prove its Theorems 8 and 10)
- Impagliazzo–Wigderson (1997) and Klivans–van Melkebeek, relative to an oracle $A$: a function on $\lceil\log n\rceil$ bits that $A$-oracle circuits of size $n^{\varepsilon}$ cannot compute gives a generator with seed length $O(\log n)$ and output length $n$ that fools $A$-oracle circuits of size $n$ (journal Theorem 30, Theorem 19 of the ECCC edition, used in the proofs of its Lemmas 20 and 23)

## Depends on

- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)
- [Time-bounded Kolmogorov complexity K^t and Levin's Kt](../../../kolmogorov-complexity/time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md)
- [Kolmogorov complexity](../../../kolmogorov-complexity/k.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)
- [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Distinguishers for the Nisan–Wigderson generator give short time-bounded descriptions](../../../kolmogorov-complexity/time-bounded-kolmogorov-complexity/nisan-wigderson-reconstruction-gives-short-descriptions.md)
- [TQBF is PSPACE-complete](../../../completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994 (Definitions 3 and 6, Theorems 7, 8 and 10 to 13, Corollary 9, numbering of the ECCC TR02-028 revision 1 edition; Proposition 5 of the journal version for the universal machine).
