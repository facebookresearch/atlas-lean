# Kummer isomorphism for an elliptic curve over a finite field

**Lemma (Bruin, §3 and the opening of §4).** Let $E$ be an elliptic curve over a finite field $k$ with $q$ elements, let $\bar k$ be an algebraic closure, and let $n$ be a positive divisor of $q-1$. Write $G_k=\operatorname{Gal}(\bar k/k)$ and $E[n](\bar k)=\ker([n]:E(\bar k)\to E(\bar k))$, where $[n]$ is multiplication by $n$. The connecting homomorphism for $[n]$ induces an isomorphism

$$
E(k)/nE(k)\xrightarrow{\sim} H^1(G_k,E[n](\bar k)),\qquad R+nE(k)\longmapsto [\tau\mapsto\tau S-S],
$$

where $R\in E(k)$ and $S\in E(\bar k)$ is any point with $[n]S=R$. Here $H^1$ is continuous group cohomology. Exactness gives $nE(k)$ as the kernel of the connecting homomorphism, and Lang’s vanishing of $H^1(G_k,E(\bar k))$ gives its surjectivity.

## Sources

- P. Bruin, “The Tate pairing for Abelian varieties over finite fields”, *Journal de Théorie des Nombres de Bordeaux* 23(2):323–328, 2011, doi:10.5802/jtnb.764; [author’s version](https://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf), §3, the connecting homomorphism and its induced isomorphism, and §4, the specialization to multiplication by $n$ on a Jacobian.
