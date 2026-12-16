# An invariant measure reconstructed from a finite section

Let $(X,\mathcal A)$ be a measurable space, let $T:X\to X$ be [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md), and let $Y\in\mathcal A$ satisfy $\bigcup_{n\ge1}T^{-n}Y=X$. Put $\varphi(x)=\min\{n\ge1:T^nx\in Y\}$ for $x\in X$ and $T_Y(y)=T^{\varphi(y)}y$ for $y\in Y$. Let $\nu$ be a finite measure on $(Y,\mathcal A|_Y)$, where $\mathcal A|_Y=\{Y\cap A:A\in\mathcal A\}$, such that $\nu(T_Y^{-1}B)=\nu(B)$ for every $B\in\mathcal A|_Y$. Then

$$
\mu(A)=\sum_{n\ge0}\nu\bigl(Y\cap\{\varphi>n\}\cap T^{-n}A\bigr),\qquad A\in\mathcal A,
$$

defines a measure on $(X,\mathcal A)$ satisfying $\mu(T^{-1}A)=\mu(A)$ for every $A\in\mathcal A$ and $\mu(B)=\nu(B)$ for every $B\in\mathcal A|_Y$. For every $E\in\mathcal A$, $\mu$-almost every $x\in E$ has infinitely many positive integers $k$ with $T^kx\in E$. Moreover, if every $B\in\mathcal A|_Y$ with $T_Y^{-1}B=B$ satisfies $\nu(B)=0$ or $\nu(Y\setminus B)=0$, then every $A\in\mathcal A$ with $T^{-1}A=A$ satisfies $\mu(A)=0$ or $\mu(X\setminus A)=0$.

## Expansion

- Prove that for every $A\in\mathcal A$, $T_Y^{-1}(Y\cap A)=\bigcup_{k\ge1}(Y\cap\{\varphi=k\}\cap T^{-k}A)$, with pairwise disjoint sets in the union (Zweimüller, 2009, §2, (2.4), p. 8).
- Prove that $Y\cap\{\varphi>n\}$ is the disjoint union of $Y\cap\{\varphi=n+1\}$ and $Y\cap\{\varphi>n+1\}$ for every integer $n\ge0$ (Zweimüller, 2009, §2, proof of Proposition 3(i), p. 8).
- Prove that for every $A\in\mathcal A$, $\mu(T^{-1}A)=\sum_{n\ge1}\nu(Y\cap\{\varphi=n\}\cap T^{-n}A)+\sum_{n\ge1}\nu(Y\cap\{\varphi>n\}\cap T^{-n}A)$ (Zweimüller, 2009, §2, proof of Proposition 3(i), p. 8).
- Prove that $\sum_{n\ge1}\nu(Y\cap\{\varphi=n\}\cap T^{-n}A)=\nu(Y\cap A)$ for every $A\in\mathcal A$ (Zweimüller, 2009, §2, proof of Proposition 3(i), pp. 8–9).
- Prove that $Y\cap\{\varphi>n\}\cap T^{-n}A$ is empty for every measurable $A\subseteq Y$ and every integer $n\ge1$ (Zweimüller, 2009, §2, proof of Proposition 3(i), p. 9).
- Prove that $\bigcup_{n\ge N}T^{-n}Y=X$ for every integer $N\ge1$ (Zweimüller, 2009, §2, proof of Proposition 3(ii), p. 9).
- Prove that $\sum_{k=0}^n1_Y(T^kx)\to\infty$ for every $x\in X$ (Zweimüller, 2009, §2, proof of Proposition 3(ii), p. 9).
- Prove that for every measurable $W\subseteq X$ whose inverse images $T^{-j}W$, $j\ge0$, are pairwise disjoint, $\int_W\sum_{k=0}^n1_Y(T^kx)\,d\mu(x)\le\nu(Y)$ for every integer $n\ge0$ (Zweimüller, 2009, §2, proof of Proposition 3(ii), p. 9).
- Prove that $\int_W\lim_{n\to\infty}\sum_{k=0}^n1_Y(T^kx)\,d\mu(x)=\lim_{n\to\infty}\int_W\sum_{k=0}^n1_Y(T^kx)\,d\mu(x)$ (used without proof in Zweimüller, 2009, §2, proof of Proposition 3(ii), p. 9).
- Prove that $\mu(W)=0$ for every measurable $W\subseteq X$ whose inverse images $T^{-j}W$, $j\ge0$, are pairwise disjoint (Zweimüller, 2009, §2, proof of Proposition 3(ii), p. 9).
- Prove that [nullity of wandering sets](wandering-and-conservative-parts.md), expressed as nullity of all measurable sets with pairwise disjoint inverse images, implies that almost every point of every measurable set returns to it infinitely often (used without proof in Zweimüller, 2009, §2, proof of Proposition 3(ii), p. 9).
- Prove that a measurable $A\subseteq X$ with $T^{-1}A=A$ satisfies $T_Y^{-1}(Y\cap A)=Y\cap A$ (Zweimüller, 2009, §2, proof of Proposition 3(iii), p. 9).
- Prove that for a measurable $A\subseteq X$ with $T^{-1}A=A$ and $\nu(Y\cap A)=0$, $\mu(T^{-n}Y\cap A)=0$ for every integer $n\ge1$ (Zweimüller, 2009, §2, proof of Proposition 3(iii), p. 9).
- Prove that for a measurable $A\subseteq X$ with $T^{-1}A=A$ and $\nu(Y\cap(X\setminus A))=0$, $\mu(T^{-n}Y\cap(X\setminus A))=0$ for every integer $n\ge1$ (Zweimüller, 2009, §2, proof of Proposition 3(iii), p. 9).

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Which part of a system can wander?](wandering-and-conservative-parts.md)

## Sources

R. Zweimüller, *Surrey Notes on Infinite Ergodic Theory*, LMS Graduate School on Ergodic Theory, University of Surrey, lecture notes revised 8 April 2009, [author-hosted notes](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=8): §2, Proposition 3 and its proof, (2.4)–(2.5), pp. 8–9.
