# Next eigenvalue after a finite family of eigenvectors

Let $T$ be a compact self-adjoint
operator on a Hilbert space $H$ over $\mathbb{R}$ or $\mathbb{C}$, let $u_1, \dots, u_n \in H$ and
scalars $\mu_1, \dots, \mu_n$ satisfy $T u_i = \mu_i u_i$ for every $i$, and let $S$ be the
orthogonal complement of the span of $u_1, \dots, u_n$. If $S \neq \{0\}$, then
there are a real number $r$ and a unit vector $v$ with $\langle v, u_i \rangle = 0$ for every $i$,
$Tv = rv$ and $\langle Tv, v \rangle = r$, such that $|\langle Tx, x \rangle| \le |r|$ for
every unit vector $x \in S$. In particular $v \in S$, so $|r|$ is the maximum of
$|\langle Tx, x \rangle|$ over unit vectors $x \in S$.

The vectors $u_i$ need not be orthonormal, or even nonzero. The case in which $Tz \neq 0$ for
some $z \in S$ (then $r \neq 0$) is a special case; if $T$ vanishes on $S$, any unit vector of
$S$ works with $r = 0$.
