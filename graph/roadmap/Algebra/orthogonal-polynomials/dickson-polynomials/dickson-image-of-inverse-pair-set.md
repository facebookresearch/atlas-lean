# The Dickson image of an inverse-pair set

**Lemma (Bluher, §2, Lemma 2.3, p. 6).** Let $\mathbb F_q$ have characteristic $p$ and algebraic closure $\overline{\mathbb F}_q$. Let $d,n\ge1$ with $p\nmid d$, and put $g=\gcd(d,n)$. For a positive integer $m$, set $H_m=\{u+u^{-1}:u\in\overline{\mathbb F}_q^\times,\ u^m=1\}$. Let $D_n$ be the first-kind Dickson polynomial at parameter one, evaluated with its integer coefficients mapped into $\overline{\mathbb F}_q$. Its set of values on $H_d$ is

$$
D_n(H_d)=H_{d/g}\subseteq H_d.
$$

**Proof.** The inverse-pair identity sends the sum represented by $u$ to the sum represented by $u^n$. The power map sends the $d$th roots of unity onto the $(d/g)$th roots, so the representatives of the output sums give exactly $H_{d/g}$. Every $(d/g)$th root is also a $d$th root because $d/g$ divides $d$, giving the containment.

## Depends on

- [Dickson polynomials commute with coefficient maps](coefficient-map.md)
- [Evaluating a first-kind Dickson polynomial on an inverse pair](inverse-pair.md)
- [The power map on roots of unity in finite characteristic](power-map-on-roots-of-unity.md)

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §1, p. 1 (inverse-pair identity), and §2, Lemmas 2.2–2.3, p. 6. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
