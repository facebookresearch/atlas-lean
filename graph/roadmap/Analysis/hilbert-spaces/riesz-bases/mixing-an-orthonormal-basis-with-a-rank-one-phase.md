# Sharp Riesz bounds for mixing an orthonormal basis with a rank-one phase

Let $(e_j)_{j\ge1}$ be an orthonormal basis in a complex Hilbert space and $v$ a unit vector. Use inner products linear in the second variable. For $|\lambda|=1$, let $U=I+(\lambda-1)v\langle v,\cdot\rangle$. For any subset $E\subseteq\mathbb N$ use the vectors $f_j=Ue_j$ for $j\in E$ and $f_j=e_j$ for $j\notin E$. Put

$$
 p_E=\sum_{j\in E}|\langle e_j,v\rangle|^2,\qquad r_E=|\lambda-1|\sqrt{p_E(1-p_E)}.
$$

For every square-summable scalar sequence $c$ one has the sharp bounds

$$
 (1-r_E)\|c\|_2^2\le\left\|\sum_j c_j f_j\right\|^2\le(1+r_E)\|c\|_2^2.
$$

The mixed family is a Riesz basis except precisely when $\lambda=-1$ and $p_E=1/2$. In that case its synthesis map has a one-dimensional kernel and a closed range of codimension one. Moreover, let $d=\inf_E |p_E-1/2|$. The optimal lower and upper squared bounds that hold simultaneously for all choices of $E$ are $1\mp|\lambda-1|\sqrt{1/4-d^2}$, respectively. The infimum defining $d$ is attained. In particular, if every choice gives a basis, the lower bound is uniformly positive over all choices.

## Depends on

- [Riesz basis of a Hilbert space](is-riesz-basis.md): a Riesz basis is the image of an orthonormal basis under a bounded invertible operator. A positive lower synthesis bound alone does not prove surjectivity, which will be checked separately.
- [Rank-one operators on $\ell^2$ are compact](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/is-compact-operator-rank-one.md): $v\langle v,\cdot\rangle$ is the rank-one orthogonal projection onto the line of $v$. Thus $U$ acts there by $\lambda$ and on the orthogonal complement by the identity, so is unitary.

## Proof depends on

- [The unit vectors form a Schauder basis of ℓᵖ](../../banach-spaces/sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md): use the isometric coefficient identification $c\leftrightarrow\sum_jc_je_j$ by the basis expansion and Parseval. Let $P$ project onto the coordinates in $E$, $Q=I-P$, $w=Pv$ and $y=Qv$. In these coordinates the mixed synthesis operator is $T=UP+Q=I+(\lambda-1)v\langle w,\cdot\rangle$: this holds on finite sums and hence on the whole space by boundedness and convergence of coordinate truncations. We have $\|w\|^2=p_E$, $\|y\|^2=1-p_E$.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): write the coefficient vector as $x+z$ with $x=Px$, $z=Qz$. Since $Tx=Ux$, $Tz=z$, the diagonal terms in $\|T(x+z)\|^2$ are $\|x\|^2+\|z\|^2$. The cross term has absolute value at most $2|\lambda-1|\,\|w\|\,\|y\|\,\|x\|\,\|z\|$, using $\langle x,z\rangle=0$. This is at most $r_E(\|x\|^2+\|z\|^2)$. If $r_E>0$, take $x$ parallel to $w$ and $z$ parallel to $y$ of equal nonzero norms. The relative phase can make the cross term either its positive maximum or its negative minimum, so both bounds are attained. If $r_E=0$ there is no cross term and the squared norm is unchanged.
- [Riesz bases are linearly independent](linear-independent.md): for invertibility put $B=v\langle w,\cdot\rangle$; then $B^2=p_E B$. If $d_E=1+(\lambda-1)p_E\ne0$, direct multiplication gives $T^{-1}=I-(\lambda-1)B/d_E$. The convex combination $(1-p_E)+p_E\lambda$ vanishes exactly when $p_E=1/2$ and $\lambda=-1$. There $Tv=0$, and $Tx=0$ forces $x$ proportional to $v$. Also $\langle w,Tx\rangle=0$ for all $x$ while $T$ fixes $w^\perp$ pointwise. Consequently its range is exactly $w^\perp$. This need not produce a dependence with finite support; the kernel is asserted for the full square-summable coefficient space.
- [Paley–Wiener stability theorem](is-riesz-basis-of-tsum-norm-sq-lt-one.md): the general small-perturbation criterion is only sufficient; here the exact uniform constants follow from the attainable subset masses. From any sequence of subsets choose a subsequence whose indicators converge on every coordinate, by successive extraction and a diagonal subsequence. For the limiting subset the masses converge too: beyond the first $N$ coordinates the total error is bounded by $\sum_{j>N}|\langle e_j,v\rangle|^2\to0$. Thus the subset masses form a compact subset of $[0,1]$. Their distance $d$ from $1/2$ is attained, and $p_E(1-p_E)=1/4-(p_E-1/2)^2$ gives the asserted common bounds. These are sharp by taking a minimizing subset and the coefficient vectors above. A zero common lower bound therefore forces an actual singular choice.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=59), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.2, Theorem 1.3, (1.21)–(1.22), printed p. 47, for orthonormal basis expansion and Parseval. The sharp mixed-basis bounds, the exceptional reflection and its range, and the compact subset-mass test for uniformity are deductions here.
