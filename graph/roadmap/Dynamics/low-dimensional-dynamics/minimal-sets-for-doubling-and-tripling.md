# Minimal sets for doubling and tripling on the circle

On the additive circle $\mathbb T=\mathbb R/\mathbb Z$, let $D(x)=2x$ and $T(x)=3x$. A common minimal set is a nonempty closed set $M$ with $D(M)\subseteq M$ and $T(M)\subseteq M$ which contains no smaller nonempty closed set with both properties. **Furstenberg’s minimal-set theorem:** every common minimal set is finite and consists of rational points. For comparison, tripling preserves the image of the ternary Cantor set: this is an infinite, closed, proper subset, and tripling shifts its ternary digits in $\{0,2\}$. This example asserts invariance, not minimality.

## Expansion

Derived here, not stated by the cited sources: the following proof sketch follows the plan of Benoist and Paulin's exercise, parts (2)–(5), and their indications for (3) and for (4)(d)–(e). Its arguments for the density in (2), for the choice of the sets $M_n$, for (4)(b) and (4)(c), and for rationality are its own.

**Why small differences spread.** Write $\Sigma=\{2^r3^s:r,s\in\mathbb Z_{\ge0}\}$ in increasing order $u_0<u_1<\cdots$. Then $u_{j+1}/u_j\to1$. Indeed, put $a=\log 2$ and $b=\log 3$. The ratio $b/a$ is irrational by unique factorisation. The nonnegative multiples of $b$ modulo $a$ are dense: for each nonzero integer $h$, the Weyl average for $sb/a$ is a geometric sum with ratio $e^{2\pi i h b/a}\ne1$, divided by its length. For any $0<\eta<a$, choose a finite initial segment of these residues with every circular gap less than $\eta$. For every sufficiently large $t$, one of the selected $sb$ has residue at distance less than $\eta$ **behind** $t$ modulo $a$. Adding a nonnegative integer multiple of $a$ puts it in $(t-\eta,t]$. Thus the gaps in the ordered logarithms of $\Sigma$ tend to zero.

Fix $0<\varepsilon<1$ and take $J$ so large that $u_{j+1}/u_j\le1+\varepsilon$ for $j\ge J$. If $0<x<\varepsilon/u_J$, the real numbers $u_j x$ start below $\varepsilon$ at $J$ and increase by at most $\varepsilon$ at each step until they cross $1$. Their images on the circle are $\varepsilon$-dense. Reflection gives the same conclusion for small negative $x$. For this first step, take any infinite closed $M$ invariant under both multipliers. Compactness supplies distinct points of $M$ arbitrarily close to each other. The compact, symmetric, $\Sigma$-invariant difference set $M-M$ therefore contains arbitrarily small positive representatives and must be the whole circle. **This does not yet say that $M$ is the whole circle.**

**Pass to multipliers that fix a finite grid.** Assume from now on, for contradiction, that $M$ is infinite and jointly minimal. For $n\ge1$ put $S_n=\{s\in\Sigma:s\equiv1\pmod {5^n}\}$. Choose nonempty compact $S_n$-minimal sets $M_n$ with $M_1\subseteq M$ and $M_{n+1}\subseteq M_n$. Such a choice follows successively by intersecting descending chains of compact invariant sets, since $S_{n+1}\subseteq S_n$. For $h\in S_n$, the image $hM_n$ is a nonempty compact $S_n$-invariant subset of $M_n$, so $hM_n=M_n$. Likewise $sM=M$ for every $s\in\Sigma$.

Every residue of $t\in\Sigma$ is a unit modulo $5^n$. If $s,t\in\Sigma$ have the same residue, choose $k\ge1$ with $t^k\equiv1\pmod{5^n}$. Both $t^k$ and $st^{k-1}$ belong to $S_n$. Hence $sM_n=st^kM_n=tM_n$. Take a finite set $R_n\subset\Sigma$ of representatives of the attained residues. The union of the sets $tM_n$ for $t\in R_n$ is nonempty, closed, contained in $M$ and invariant under all of $\Sigma$; minimality makes it $M$.

Set $F_n=M_n-M$. Using $tM=M$ and the union just proved gives

$$
\mathbb T=M-M=\bigcup_{t\in R_n}tF_n.
$$

One of these finitely many closed images has interior. Its inverse image under multiplication by $t$ has interior too and is a finite union of translates of the closed set $F_n$ (translate by the kernel of multiplication by $t$). A finite union of closed sets with empty interior has empty interior, so $F_n$ contains an interval. It is $S_n$-invariant. A positive power of $2$ greater than $1$ belongs to $S_n$, and a sufficiently high iterate maps that interval onto the circle. Thus $M_n-M=\mathbb T$ for every $n$.

**Keep the first point of a difference fixed.** For each integer $n\ge1$ and each $m\in\mathbb Z$, put $\theta=m/5^n\bmod 1$ and fix any $\xi\in M_n$. Write $\theta=\xi_0-z_0$ with $\xi_0\in M_n$ and $z_0\in M$. The $S_n$-orbit of $\xi_0$ is dense in $M_n$ by minimality. Choose $s_j\xi_0\to\xi$ with $s_j\in S_n$. Every $s_j$ fixes $\theta$, so $s_jz_0=s_j\xi_0-\theta\to\xi-\theta\in M$. Choose a single $\xi$ in the nested intersection of the $M_n$. The points $\xi-m/5^n$ form a dense subset of the circle contained in $M$. This would give $M=\mathbb T$, impossible for a common minimal set because $\{0\}$ is proper and common invariant. Consequently $M$ is finite. For each $x\in M$ two distinct powers of $2$ have the same value at $x$; a nonzero integer therefore annihilates $x$, proving rationality.

## Depends on

- [Torus](../ergodic-theory/lax-approximation-theorem/torus.md)

## Proof depends on

- [Weyl’s criterion](../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md)

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=24), §3.4, E.3.13(1)–(5), printed pp. 24–25: the theorem in its introduction (p. 24), the Cantor set in (1), and finiteness with rational points in (3)(c); §3.5, indications on pp. 25–26. This is the **minimal-set** conclusion of that exercise, not a classification of invariant measures or a proof here that every infinite invariant closed set equals the circle.
