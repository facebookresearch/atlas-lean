# Error of a tournament radius minimizer

Fix positive integers $d,k$ and block means $z_1,\ldots,z_k\in\mathbb R^d$.
Use the Lugosi–Mendelson tournament: $x\in T_a$ if at least $k/2$ indices
$j$ satisfy $\|z_j-x\|_2\le\|z_j-a\|_2$. Write
$R(a)=\sup_{x\in T_a}\|x-a\|_2$ for the radius about $a$.

Let $\mu\in\mathbb R^d$ and $r\ge 0$. If $R(\mu)\le r$, then every
$\hat\mu\in\arg\min_{a\in\mathbb R^d}R(a)$ satisfies

$$
\|\hat\mu-\mu\|_2\le r.
$$

## Depends on

- [Lugosi–Mendelson median-of-means tournament estimator](../median-of-means-tournament-estimator.md)

## Proof depends on

None.

## Sources

- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, [arXiv:1906.04280v1](https://arxiv.org/abs/1906.04280v1) (2019), §3.4, (3.3) on p. 24 for the tie convention and radius, and the deduction of Theorem 8 from Theorem 9 on p. 25 for the deterministic implication.
