# Three-unitary criterion for approximate projection conjugacy

**Lemma (Cao, Yao and Zhou, Proposition 2.10).** Let $M$ be a type II$_1$ factor with normalized trace $\tau$, operator-norm unit ball $M_1$, and $2$-norm $\|a\|_2=\tau(a^*a)^{1/2}$. Write $[a,b]=ab-ba$. Assume:

1. For every finite $F\subseteq M_1$ and $\varepsilon_0>0$, there are a finite $G\subseteq M_1$ and $\delta_0>0$ such that whenever equal-trace projections $p,q\in M$ satisfy $\|[p,y]\|_2<\delta_0$ and $\|[q,y]\|_2<\delta_0$ for all $y\in G$, there is a unitary $w\in M$ with $\|wpw^*-q\|_2<\varepsilon_0$ and $\|[w,x]\|_2<\varepsilon_0$ for all $x\in F$.
2. For every nonempty finite family of unitaries $u_1,\ldots,u_d\in M$ and $\delta,\rho>0$, there is a set $H$ of at most three unitaries in $M$ such that every projection $p\in M$ with $\|[p,h]\|_2<\delta$ for all $h\in H$ admits a projection $p_0\in M$ with $\tau(p_0)=\tau(p)$, $\|p-p_0\|_2<6\delta$, and $\|[p_0,u_j]\|_2<\rho$ for each $j$.

Then for every integer $n\geq1$ and finite $F\subseteq M_1$ with $|F|\leq n$, there is a set $H$ of at most three unitaries in $M$ such that any equal-trace projections $p,q\in M$ satisfying

$$
\|[p,h]\|_2<1/(13n),\qquad \|[q,h]\|_2<1/(13n)\qquad(h\in H)
$$

admit a unitary $w\in M$ with $\|wpw^*-q\|_2<1/n$ and $\|[w,x]\|_2<1/n$ for all $x\in F$.

**Proof.** Set $\delta=1/(13n)$ and choose $G,\delta_0$ from the first hypothesis with $\varepsilon_0=\delta$. For each $y\in G$, write $y=h+ik$ with self-adjoint contractions $h=(y+y^*)/2$ and $k=(y-y^*)/(2i)$ in $M$. Functional calculus makes $u_y=h+i(1-h^2)^{1/2}$ and $v_y=k+i(1-k^2)^{1/2}$ unitaries in $M$, since each positive square root commutes with its corresponding contraction. Thus $y=(u_y+u_y^*)/2+i(v_y+v_y^*)/2$. For a projection $e\in M$ and a unitary $u\in M$, $[e,u^*]=-[e,u]^*$, so $\|[e,u^*]\|_2=\|[e,u]\|_2$ by traciality. With $V=\{u_y,v_y:y\in G\}$ (or $V=\{1\}$ if $G$ is empty), the triangle inequality gives

$$
\|[e,y]\|_2\leq\|[e,u_y]\|_2+\|[e,v_y]\|_2\leq2\max_{u\in V}\|[e,u]\|_2\qquad(y\in G).
$$

Apply the second hypothesis to $V$ with $0<\rho<\delta_0/2$ to obtain $H$. Given $p,q$ as in the conclusion, perturb them using $H$ to $p_0,q_0$. The perturbed projections still have equal trace, and their commutator norms with each member of $G$ are less than $2\rho<\delta_0$. The first hypothesis supplies a unitary $w$ for $p_0,q_0$. By unitary invariance and the triangle inequality,

$$
\|wpw^*-q\|_2\leq\|p-p_0\|_2+\|wp_0w^*-q_0\|_2+\|q_0-q\|_2<6\delta+\delta+6\delta=1/n.
$$

For every $x\in F$, the first hypothesis also gives $\|[w,x]\|_2<\delta<1/n$.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Sources

- X. Cao, Z. Yao and X. Zhou, [Super McDuff and uniformly super McDuff II$_1$ factor](https://arxiv.org/abs/2611.04842v1), Section 2, Lemma 2.5, p. 5, and Proposition 2.10, equations (2.13)–(2.16), pp. 12–13.
