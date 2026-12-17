# Kato–Rellich theorem

Let $\mathcal H$ be a complex Hilbert space, let $A$ be a self-adjoint operator in $\mathcal H$, and let $B$ be a [symmetric operator](symmetric-operator.md) with $D(A)\subseteq D(B)$ whose $A$-bound is less than one: there are $a<1$ and $b\ge0$ with $\|Bf\|\le a\|Af\|+b\|f\|$ for all $f\in D(A)$. Then $A+B$, with domain $D(A)$, is self-adjoint. If moreover $A$ is bounded below, that is $\langle f,Af\rangle\ge\gamma\|f\|^2$ on $D(A)$ for some real $\gamma$, then $A+B$ is bounded below.

## Depends on

- [Symmetric operator](symmetric-operator.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness of a densely defined operator.

## Proof depends on

None.

## Expansion

- Prove that $\|BR_A(\pm i\lambda)\|<1$ for some $\lambda>0$, where $R_A(z)=(A-z)^{-1}$: the $A$-bound of $B$ is the limit of $\|BR_A(\pm i\lambda)\|$ as $\lambda\to\infty$ (Teschl, 2014, §6.1, Lemma 6.3, p. 158).
- Prove that $A+B\pm i\lambda$, with domain $D(A)$, maps onto $\mathcal H$, being $(I+BR_A(\pm i\lambda))(A\pm i\lambda)$ with both factors onto (Teschl, 2014, §6.1, proof of Theorem 6.4, p. 159).
- Prove that a symmetric operator $S$ with $\operatorname{Ran}(S+z)=\operatorname{Ran}(S+\bar z)=\mathcal H$ for one $z\in\mathbb C$ is self-adjoint (Teschl, 2014, §2.2, Lemma 2.3, pp. 71–72).
- Prove that if $A$ is bounded below, then the $A$-bound of $B$ is also the limit of $\|BR_A(-\lambda)\|$ as $\lambda\to\infty$, so that $\|BR_A(-\lambda)\|<1$ for all large $\lambda>0$ (stated without proof in Teschl, 2014, §6.1, Lemma 6.3 and the estimate (6.3), p. 158).
- Prove that if $-\lambda$ lies in the resolvent set of $A$ and $\|BR_A(-\lambda)\|<1$, then $-\lambda$ lies in the resolvent set of $A+B$, since $A+B+\lambda=(I+BR_A(-\lambda))(A+\lambda)$ (Teschl, 2014, §6.1, proof of Theorem 6.4, p. 159).
- Prove that a self-adjoint operator $C$ whose resolvent set contains $(-\infty,-\lambda_0]$ satisfies $\langle f,Cf\rangle\ge-\lambda_0\|f\|^2$ on $D(C)$ (Teschl, 2014, §2.4, Theorem 2.19 and its proof, pp. 86–87).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., online edition (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), read; published as AMS Graduate Studies in Mathematics 157, 2014; §6.1, Theorem 6.4 (Kato–Rellich) with proof, p. 159, and Lemma 6.3, p. 158; Lemma 2.3, pp. 71–72. Teschl also allows an essentially self-adjoint $A$ and gives the explicit lower bound (6.4); the page states only that a lower bound exists.
