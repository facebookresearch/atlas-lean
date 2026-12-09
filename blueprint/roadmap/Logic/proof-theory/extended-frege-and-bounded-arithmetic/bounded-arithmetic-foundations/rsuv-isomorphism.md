# The RSUV isomorphism between one-sorted and two-sorted bounded arithmetic

For every integer $i \ge 1$, Buss's one-sorted theory $S^i_2$ (respectively $T^i_2$) is RSUV-isomorphic to Cook and Nguyen's two-sorted theory $V^i$ (respectively $TV^i$), linking binary integers in $S^i_2$ with finite strings in $V^i$.

Let $i \ge 1$ be an integer. Consider on the one hand Buss's one-sorted theories $S^i_2$ and $T^i_2$ in language $L_2$, and on the other hand Cook and Nguyen's two-sorted theories in $\mathcal{L}^2_A$:

- $V^i := V^0 + \Sigma^B_i\text{-}\mathrm{IND}$ (equivalently $V^0 + \Sigma^B_i\text{-}\mathrm{COMP}$, corresponding to Takeuti's $V^i_1$ in second-order bounded arithmetic); and
- $TV^i$ (extending $V^0$ by $\Sigma^B_i$-induction over finite strings ordered lexicographically as binary numbers of length bounded by a number parameter $n$, corresponding to one-sorted $\Sigma^b_i\text{-}\mathrm{IND}$; note that Takeuti's $V^i_2$ is an exponential-level theory rather than $TV^i$).

**Theorem (Razborov; Takeuti; Cook–Nguyen).** For every integer $i \ge 1$, there exist explicit syntactic translations $(\cdot)^\#$ from $\mathcal{L}^2_A$-sentences to $L_2$-sentences and $(\cdot)^\flat$ from $L_2$-sentences to $\mathcal{L}^2_A$-sentences (mapping two-sorted strings $X$ to one-sorted binary integers $x$ and two-sorted numbers $n$ to lengths $|y|$ of one-sorted numbers, and conversely) such that:

1. For every $\mathcal{L}^2_A$-sentence $\Phi$, $V^i \vdash \Phi \iff S^i_2 \vdash \Phi^\#$ (and $TV^i \vdash \Phi \iff T^i_2 \vdash \Phi^\#$).
2. For every $L_2$-sentence $\Psi$, $S^i_2 \vdash \Psi \iff V^i \vdash \Psi^\flat$ (and $T^i_2 \vdash \Psi \iff TV^i \vdash \Psi^\flat$).
3. The translations are mutually inverse up to provable equivalence in the respective theories: $V^i \vdash \Phi \leftrightarrow (\Phi^\#)^\flat$ and $S^i_2 \vdash \Psi \leftrightarrow (\Psi^\flat)^\#$.

In particular, $S^1_2$ is RSUV-isomorphic to $V^1$, $T^1_2$ is RSUV-isomorphic to $TV^1$, and $S_2$ is RSUV-isomorphic to $V = \bigcup_{i \ge 1} V^i$.

**Proof sketch.** Given a model $\mathcal{M} \models S^i_2$, define the two-sorted structure $\mathcal{M}^\flat = (\mathrm{Log}(\mathcal{M}), \mathcal{M})$ whose number sort consists of the lengths $\{|a| : a \in M\}$ and whose string sort consists of all elements of $M$ viewed via their binary bit expansions ($j \in X_a \iff \mathrm{Bit}(j, a) = 1$); $\Sigma^b_i\text{-}\mathrm{PIND}$ in $\mathcal{M}$ yields $\Sigma^B_i\text{-}\mathrm{IND}$ on $\mathrm{Log}(\mathcal{M})$. Conversely, given a two-sorted model $(N_1, N_2) \models V^i$, interpret one-sorted numbers as the finite binary strings in $N_2$ equipped with binary arithmetic and smash operations definable in $V^1 \subseteq V^i$, recovering $S^i_2$ (and similarly matching $\Sigma^b_i\text{-}\mathrm{IND}$ with $TV^i$).

## Depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Cook–Nguyen two-sorted theory V^1](two-sorted-theory-v1.md)

## Proof depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Equivalence of PIND and LIND over BASIC](equivalence-of-pind-and-lind.md)
- [Witnessing theorem for V^1 and characterization of FP](v1-characterizes-fp.md)

## Sources

- A. A. Razborov, "An equivalence between second order bounded domain bounded arithmetic and first order bounded arithmetic", in *Arithmetic, Proof Theory, and Computational Complexity* (P. Clote and J. Krajíček, eds.), Oxford University Press, 1993, pp. 247–277 (RSUV isomorphism between $S^i_2$ and $V^i_1$).
- G. Takeuti, "RSUV isomorphisms", in *Arithmetic, Proof Theory, and Computational Complexity* (P. Clote and J. Krajíček, eds.), Oxford University Press, 1993, pp. 364–386 (general RSUV isomorphism).
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press, 2010, [doi:10.1017/CBO9780511676277](https://doi.org/10.1017/CBO9780511676277) (Chapter VIII, Section VIII.8, pp. 256–266: RSUV isomorphism between $S^i_2 / T^i_2$ and $V^i / TV^i$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 5.5: RSUV isomorphism).
