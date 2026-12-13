# Inverse intervals and distortion for the Gauss map

A digit tells us which inverse of the fractional reciprocal to take. A word tells us how to compose those inverses. The resulting intervals shrink with word length, but the Jacobian on any one of them varies by a bounded factor relative to its mean. This gives both the symbolic description of the map and a proof of ergodicity that does not use a spectral gap.

## Expansion

- On $I=[0,1]$ set $G(0)=0$ and $G(x)=1/x-\lfloor1/x\rfloor$ for $x>0$. For each integer $k\ge1$, the branch with first digit $k$ maps $(1/(k+1),1/k]$ bijectively onto $[0,1)$; its inverse $b_k(y)=1/(k+y)$ extends to $I$. The extension at $y=1$ is not a right inverse there.

- For $U=I\setminus\mathbb Q$ and a nonempty word $w=(k_1,\ldots,k_n)$ of positive digits, the inverse of $G^n$ on its irrational cylinder $C_w$ is $b_w=b_{k_1}\circ\cdots\circ b_{k_n}:U\to C_w$. With convergent-matrix columns $(p',q')^t,(p,q)^t$, its extension is $(p+p'y)/(q+q'y)$; the hull $b_w(I)$ has length $1/[q(q+q')]$.

- Reading the successive digits conjugates $G|_U$ to the one-sided shift on sequences of positive integers with the discrete-alphabet product topology. The clopen cylinders generate the Borel sets of $U$: at depth $n$ the denominator satisfies $q_n\ge n$, so the hull lengths tend uniformly to zero.

- If $m$ denotes length measure on $I$, then $|b_w'(y)|=(q+q'y)^{-2}$ lies between $m(C_w)/2$ and $2m(C_w)$ throughout $I$, independently of the symbols and depth. Removing rationals does not change the length.

- The probability $\mu=h\,dm$, with $h(x)=1/[(1+x)\log 2]$, is invariant under $G$: integrate by substitution on the digit intervals and sum the unweighted fixed-function identity.

- There are constants $c,C>0$ independent of $n,w,A$ such that $c\mu(C_w)\mu(A)\le\mu(C_w\cap G^{-n}A)\le C\mu(C_w)\mu(A)$ for every Borel $A\subseteq I$. Integrate the Jacobian estimate for $m$ and use the upper and positive lower bounds on $h$. Disjoint unions of cylinders at the same depth satisfy the same inequalities.

- The Gauss probability is ergodic: every Borel event invariant under $G$ modulo null sets has measure zero or one.

**Cylinder proof of ergodicity.** Work on $U$, which has full Gauss measure; rational endpoint conventions do not affect this argument. The fixed-depth cylinder partitions refine one another and generate the Borel sets. The union of their $\sigma$-algebras is therefore a generating Boolean algebra. By approximation in the probability measure $\mu$ (Paulin, Lemma 5.2, applied on p. 156), any Borel set is close in symmetric difference to an event at a single depth. At that depth there are countably many cylinders. Truncating the union of its atoms leaves a finite disjoint union, with arbitrarily small loss of measure.

For an invariant event $E$, the lower distortion estimate gives $\mu(B\cap E)\ge c\mu(B)\mu(E)$ for every such finite union $B$: at its depth $n$ one can replace $G^{-n}E$ by $E$ modulo null sets. Take unions approaching $I\setminus E$ in measure. The left side tends to zero, so $\mu(I\setminus E)\mu(E)=0$.

## Depends on

- [Convergent matrix in digit order](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/convergent-matrix.md)
- [Fundamental interval of a finite string](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/cf-cylinder.md)
- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Ergodicity via the invariant σ-algebra](../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md)
- [The Gauss law on finite strings](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/gauss-kuzmin-mass.md)

## Proof depends on

- [One-dimensional substitution with absolute Jacobian](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [The unweighted fixed-function identity](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/is-eigenvalue-one.md)

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §§6.3.1–6.3.2, pp. 48–51, especially Lemmas 6.4, 6.5, 6.8 and Proposition 6.6.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27 preliminary notes, build of 27 November 2026, §§6.2.1–6.2.2, pp. 152–155, equations (70)–(71), Lemmas 6.6, 6.8 and Proposition 6.7; for approximation by the generating algebra, Lemma 5.2 (p. 126) and its application in Lemma 6.11 (p. 156).
