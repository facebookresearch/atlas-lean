# Norm of an ideal dividing an integer

Let $K$ be a number field of degree $n = [K:\mathbb{Q}]$ with [ring of
integers](../../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
$\mathcal{O}$, let $\operatorname{N}(D) = \# (\mathcal{O} / D)$ be the [absolute
norm](../../../../../RingTheory/dedekind-domains/ideal-absolute-norm.md) of a nonzero ideal $D$ of
$\mathcal{O}$, let $d \ge 1$ be an integer, and let $D$ be an ideal of $\mathcal{O}$ with $d
\mathcal{O} \subseteq D$.

1. $\operatorname{N}(D)$ divides $d^{n}$. In particular $0 \le \log \operatorname{N}(D) \le n \log d$,
   and

    $$\Bigl\lvert -\frac{n}{2} \log d + \log \operatorname{N}(D) \Bigr\rvert \le \frac{n}{2} \log d .$$

2. If $d = p^k$ with $p$ prime and $k \ge 0$, then $\operatorname{N}(D) = p^h$ for an integer $h$ with
   $0 \le h \le n k$, and

    $$-\frac{n}{2} \log d + \log \operatorname{N}(D) = \frac{m}{2} \log p \quad \text{with } m = 2h - n k,
    \ \lvert m \rvert \le n k .$$

Since $d \mathcal{O} \subseteq D$, the quotient $\mathcal{O} / d \mathcal{O}$ maps onto $\mathcal{O} / D$,
so $\operatorname{N}(D)$ divides $\operatorname{N}(d \mathcal{O})$, and by the [norm of a principal
ideal](../../../../../RingTheory/dedekind-domains/ideal-absolute-norm-principal.md)
$\operatorname{N}(d \mathcal{O}) = \lvert \operatorname{N}_{K/\mathbb{Q}}(d) \rvert = d^{n}$. As $d^n \ne
0$, this gives $1 \le \operatorname{N}(D) \le d^n$, hence the bounds on $\log \operatorname{N}(D)$, and
the absolute value is at most $\frac{n}{2} \log d$ because $\log \operatorname{N}(D) - \frac{n}{2} \log d$
lies between $-\frac{n}{2} \log d$ and $\frac{n}{2} \log d$. If $d = p^k$, a divisor of $p^{n k}$ is
$p^h$ with $0 \le h \le n k$, and then $-\frac{n}{2} k \log p + h \log p = \frac{2h - nk}{2} \log p$
with $-nk \le 2h - nk \le nk$.

## Expansion

Statement prerequisites:

- [Absolute norm of an ideal](../../../../../RingTheory/dedekind-domains/ideal-absolute-norm.md)
- [Integral closure of ℤ in a field and the ring of integers of a number
  field](../../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)

Proof prerequisites:

- [The absolute norm of a principal
  ideal](../../../../../RingTheory/dedekind-domains/ideal-absolute-norm-principal.md), for
  $\operatorname{N}(d \mathcal{O}) = d^{n}$

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: proof of Corollaire 2.1.4, pp. 207–208
  ($\mathcal{D}_u \supset (d)$, so $\operatorname{Norme}_{\mathcal{O}/\mathbb{Z}}(\mathcal{D}_u) \supset
  d^{[K:\mathbb{Q}]}$ and $0 \le \operatorname{Log}(\operatorname{Norme}_{\mathcal{O}/\mathbb{Z}}
  (\mathcal{D}_u)) \le [K:\mathbb{Q}] \operatorname{Log}(d)$; for $d = p^n$, the norm is $p^h$ with $0
  \le h \le [K:\mathbb{Q}] n$ and $m = 2h - [K:\mathbb{Q}] n$).
