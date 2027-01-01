# Charged vacuum formula for double Hurwitz numbers

Let $P=(p_k)_{k\ge1}$ and $P'=(p'_k)_{k\ge1}$ be independent power sums and set $t_k=p_k/k$, $s_k=p'_k/k$. For a formal degree variable $X$ and branch-point variable $u$, let $\mathcal B(X)$ be the series for possibly disconnected double Hurwitz covers: a cover of degree $d$ with profiles $\mu,\nu\vdash d$ and $r$ additional fixed simple branch points contributes $X^d(u^r/r!)p_\mu p'_\nu/|\operatorname{Aut}|$. Here $p_\mu=\prod_i p_{\mu_i}$, $p'_\nu=\prod_i p'_{\nu_i}$, and $\operatorname{Aut}$ is the automorphism group of the cover. Include the empty cover with contribution $1$ and take the counts with $d<2$ and $r>0$ to be zero.

For a partition $\lambda$, write $|\lambda|=\sum_i\lambda_i$ and set

$$
f_2(\lambda)=\frac12\sum_{i\ge1}\left[(\lambda_i-i+\tfrac12)^2-(-i+\tfrac12)^2\right].
$$

Only finitely many terms are nonzero. For every $n\in\mathbb Z$, set $c_n=n(4n^2-1)/24$. Then

$$
H v_{\lambda,n}=(|\lambda|+n^2/2)v_{\lambda,n},\qquad F_2v_{\lambda,n}=(f_2(\lambda)+n|\lambda|+c_n)v_{\lambda,n}.
$$

With formal $Q^{1/2}$ and $Q^H$ acting by $Q^a$ on an $H$-eigenvector of eigenvalue $a$, one consequently has

$$
\begin{aligned}
\langle v_n,\Gamma_+(\mathbf t) Q^H e^{uF_2}\Gamma_-(\mathbf s)v_n\rangle
&=Q^{n^2/2}e^{uc_n}\sum_{\lambda}(Qe^{nu})^{|\lambda|}e^{u f_2(\lambda)}s_\lambda(P)s_\lambda(P')\\
&=Q^{n^2/2}e^{uc_n}\,\mathcal B(Qe^{nu}).
\end{aligned}
$$

The sums range over all partitions, including the empty partition; $s_\lambda$ denotes the Schur function. The matrix element may be taken over $\mathbb Q((Q^{1/2}))[[u]]$, the ring of formal series in $u$ over the field of formal Laurent series in $Q^{1/2}$.

Relative to $v_0$, the vacuum $v_n$ adds the first $n$ positive half-integers for $n>0$ and removes the first $|n|$ negative half-integers nearest zero for $n<0$. Summing their signed contributions gives energy $n^2/2$ and quadratic eigenvalue $c_n$, both zero at $n=0$. Relative to $v_n$, replacing $n-i+\tfrac12$ by $\lambda_i+n-i+\tfrac12$ adds $\lambda_i$ to the energy and adds the corresponding difference of half-squares to the quadratic eigenvalue. Summing gives $f_2(\lambda)+n|\lambda|$. Inserting the charged wedge basis and using the Schur coefficients yields the first equality.

For the second equality, the summand defining $f_2(\lambda)$ is $\sum_{j=1}^{\lambda_i}(j-i)$, so $f_2(\lambda)$ is the content sum giving the transposition class-sum eigenvalue. In the Burnside–Frobenius formula, summing the two profile factors against the respective power sums gives the two Schur functions by the Frobenius character formula. The $r$ transpositions contribute $f_2(\lambda)^r$; summing with $u^r/r!$ gives $e^{u f_2(\lambda)}$. For degrees zero and one the eigenvalue is zero, so only the term with $r=0$ remains.

## Depends on

- [Charged semi-infinite wedge and its operators](charged-semi-infinite-wedge.md)
- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)

## Proof depends on

- [Charged semi-infinite wedge and its operators](charged-semi-infinite-wedge.md)
- [Schur coefficients of the wedge vertex operators](schur-coefficients-of-wedge-vertex-operators.md)
- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](burnside-frobenius-character-formula-for-hurwitz-numbers.md)
- [Eigenvalue of the transposition class sum on Specht modules via Jucys–Murphy elements](symmetric-group-center-and-jucys-murphy-elements.md)

## Sources

- A. Okounkov, [*Toda equations for Hurwitz numbers*](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2000/0007/0004/MRL-2000-0007-0004-a010.pdf), Math. Res. Lett. 7 (2000), §§2.2–2.5, pp. 449–451, equations (3)–(7) (Schur series, shifted squares, and the charge-zero matrix element); §2.7, pp. 451–452 (energy and quadratic shifts at arbitrary charge).
