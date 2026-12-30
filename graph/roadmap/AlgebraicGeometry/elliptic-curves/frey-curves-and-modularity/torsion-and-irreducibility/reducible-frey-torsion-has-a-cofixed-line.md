# Reducible Frey torsion has a trivial quotient by a stable line

For every Frey package, suppose its $p$-torsion fails the nontrivial irreducibility predicate. Then it has a Galois-stable proper nonzero submodule $L$ such that $\sigma x-x\in L$ for every Galois element $\sigma$ and every $p$-torsion point $x$. The conclusion is about a trivial quotient, not the existence of a rational torsion point.

## Depends on

- [Frey torsion and the cofixed predicate](frey-torsion-and-cofixed-lines.md)

## Proof depends on

- [A Frey curve has no rational point of order p](no-rational-point-of-order-p-on-a-frey-curve.md)
- [Structure of the prime-power torsion of an elliptic curve](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)

## Expansion

The torsion is nontrivial: it is a plane over $\mathbb F_p$, by the structure of the prime-power torsion in characteristic zero. Let $L$ be a Galois-stable line, and let $\chi_1$ and $\chi_2$ be the characters by which the Galois group acts on $L$ and on the quotient by $L$. If $\chi_2$ is trivial, then $L$ is a cofixed line. The opposite arrangement, $\chi_1$ trivial, is ruled out by the [absence of rational points of order $p$](no-rational-point-of-order-p-on-a-frey-curve.md). What remains is to show that one of $\chi_1$ and $\chi_2$ is trivial. The pieces are:

- the product $\chi_1 \chi_2$ is the cyclotomic character modulo $p$, by the Weil pairing;
- at a prime $\ell \ne p$ of bad reduction the reduction is multiplicative, and inertia acts unipotently on the $p$-torsion, by the Tate curve, so $\chi_1$ and $\chi_2$ are unramified at $\ell$;
- at $p$, where the reduction is good or multiplicative, one of $\chi_1$ and $\chi_2$ is unramified;
- a character of the Galois group of $\mathbb Q$ that is unramified at every prime is trivial, by Minkowski's bound for the discriminant.

## Conventions

For the input carrier and the integral-to-rational comparison, see [Frey packages and their models](../trace-modularity-and-lifting/normalized-fermat-solutions-and-frey-curves.md).

## Sources

- Anthropic, [FreyPackage.frey_reducible_hasCofixedLine](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_frey_reducible_hasCofixedLine.lean#L15).
- Anthropic, [the proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md).
