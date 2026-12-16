# Two expanding branches after a snap-back return

Suppose the $C^1$ interval map $f$ has a hyperbolic repellor $p$ with a nondegenerate snap-back return. In every sufficiently small neighborhood $U$ of $p$ there are disjoint compact intervals $I_0,I_1\subseteq U$ and a positive integer $n$ such that

$$
 I_0\cup I_1\subseteq f^n(I_i)\quad(i=0,1),\qquad
 \inf_{x\in I_0\cup I_1}|(f^n)'(x)|>1.
$$

Both branches are for the same iterate $f^n$.

## Depends on

- [Snap-back orbit and nondegenerate return](snap-back-orbit-and-nondegenerate-return.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Contracting local inverse at an interval repellor](contracting-local-inverse-at-a-repellor.md)
- [Iterates of a contracting map converge to its fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): multiply the real derivatives along the return and the expanding part of each branch.

## Expansion

- Prove that there are a nondegenerate return point $q\in W$ and an integer $l\ge1$ with $f^l(q)=p$, for the neighborhood $W\subseteq U$ of $p$ on which the [contracting local inverse](contracting-local-inverse-at-a-repellor.md) $g$ is defined (not covered in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that there is $\alpha>1$ with $|f'(x)|\ge\alpha$ for every $x\in W$ (stated without proof in Teschl, 2012, Section 11.7, p. 313).
- Prove that for a localized nondegenerate return point $q\in W$ and a positive return time $l$ with $f^l(q)=p$, there are a compact interval $J\subseteq W$ containing $q$ in its interior and a number $\varepsilon>0$ such that $|(f^l)'(x)|\ge\varepsilon$ for every $x\in J$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $J$ can be shrunk while retaining these conditions so that $f^l(J)\cap J=\varnothing$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that a positive integer $m$ can be chosen with $g^m(J)\subseteq f^l(J)$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $m$ can be chosen to satisfy also $\alpha^m\varepsilon>1$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that a compact interval $K\subseteq J$ containing $q$ can be chosen with $g^m(J)\subseteq f^l(K)$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $K$ can be chosen to satisfy also $f^l(K)\subseteq g^m(W)$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $K$ can be chosen to satisfy also $g^l(f^l(K))\subseteq f^l(K)$ (not covered in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $g^m(K)\subseteq f^l(K)$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that for the positive integer $n=m+l$ one has $f^n(K)\subseteq W$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $K\subseteq f^n(K)$ (not covered in Teschl, 2012, Section 11.7, proof of Theorem 11.24).
- Prove that $|(f^n)'(x)|\ge\varepsilon\alpha^m>1$ for every $x\in K$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Define $I_1=K$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that the interval $I_0=g^l(f^l(K))$ is disjoint from $K$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $I_0\subseteq f^l(K)$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $I_0\subseteq f^n(K)$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $p\in I_0$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $I_0\subseteq f^n(I_0)$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $K\subseteq f^n(I_0)$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $I_0\subseteq g^n(W)$ (stated without proof in Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).
- Prove that $|(f^n)'(x)|\ge\alpha^n>1$ for every $x\in I_0$ (Teschl, 2012, Section 11.7, p. 314, proof of Theorem 11.24).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=325), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.7, p. 314, construction and derivative bounds on the two intervals in the proof of Theorem 11.24.
