# Three consecutive primitive elements in a finite field

Let $q$ be an odd prime power. An element of $\mathbb F_q$ is primitive if it generates the multiplicative group $\mathbb F_q^\times$, that is, if its multiplicative order is $q-1$.

There is a $g\in\mathbb F_q$ for which $g$, $g+1$ and $g+2$ are all primitive if and only if

$$
q\notin\{3,5,7,9,13,25,29,61,81,121,169\}.
$$

The increments are taken in the field: $g+2=(g+1)+1$.

## Depends on

- [The Galois field with $p^n$ elements](../../finite-field-existence.md) supplies the field of the indicated size.
- [Order of an element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) and [cyclicity of the multiplicative group](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md) specify the generator condition.

## Proof depends on

- [The eleven obstructions](primitive-triple-obstructions.md) rule out every starting point at each excluded order.
- [The sieve for three translates](primitive-triple-sieve.md) gives existence when a divisor of $q-1$ passes the numerical test.
- [Bounds on the orders left by the sieve](primitive-triple-search-bounds.md) delimit the search when no divisor passes.
- [Finite verification outside the exception list](primitive-triple-verification.md) gives existence in the remaining cases.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, [*On consecutive primitive elements in a finite field*](https://arxiv.org/pdf/1410.6210v1), *Bulletin of the London Mathematical Society* **47** (2015), 418–426, DOI `10.1112/blms/bdv018`. Locators in arXiv:1410.6210v1: Theorem 1, p. 2; consecutive translates, §2, p. 3; Theorem 5 and §4, pp. 5–6; §5, Algorithm 1 and Table 2, pp. 7–9.
