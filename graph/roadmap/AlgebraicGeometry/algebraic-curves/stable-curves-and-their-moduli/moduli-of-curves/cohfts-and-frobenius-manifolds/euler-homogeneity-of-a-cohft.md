# Euler homogeneity of a CohFT

Let $\Omega$ be a CohFT with flat unit on a finite-dimensional complex vector space $A$ with pairing $\eta$. Use Teleman's shift convention: on the formal neighborhood of $0\in A$, with parameter $t$, set

$$
\Omega^t_{g,n}(v_1,\ldots,v_n)=
\sum_{m\ge 0}\frac{(-1)^m}{m!}(\pi_m)_*
\Omega_{g,n+m}(v_1,\ldots,v_n,t,\ldots,t).
$$

Here $g,n\ge 0$, $2g-2+n>0$, $v_i\in A$, and $\pi_m$ forgets the last $m$ marks and stabilizes, with $\pi_0$ the identity. Identify each tangent space with $A$ by translation. The product $\bullet_t$ is specified by $\eta(a\bullet_t b,c)=\Omega^t_{0,3}(a,b,c)$ for $a,b,c\in A$.

Let $\xi$ be an affine Euler field of charge $d$, so that $\mathcal L_\xi(\bullet_t)=\bullet_t$ and $\mathcal L_\xi\eta=(2-d)\eta$. Regard each $\Omega^t_{g,n}$ as a covariant tensor field with values in the cohomology of $\overline{\mathcal M}_{g,n}$. Let $D$ act on cohomology of degree $r$ by $r/2$.

The theory is **homogeneous of weight $d$** for $\xi$ if for every stable pair the following identity of formal tensor fields holds:

$$
(\mathcal L_\xi+D)\Omega^t_{g,n}=\bigl((g-1)d+n\bigr)\Omega^t_{g,n}.
$$

The Lie derivative here acts on the tensor, including its input slots; $D$ acts only on its values.

## Depends on

- [CohFT axioms and flat unit](cohomological-field-theory-axioms.md)
- [Forgetting marked points](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Frobenius multiplication from three insertions](wdvv-associativity-equations-from-cohfts.md)
- [The Euler field and charge of a Frobenius manifold](dubrovin-frobenius-manifold.md)

## Sources

- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), [arXiv:0712.0160v3](https://arxiv.org/abs/0712.0160v3), Definition 7.1, Proposition 7.2, §§7.3 and 7.15, Definition 7.16 and the tensor weight in the proof of Proposition 8.12, pp. 33–34, 37 and 42.
