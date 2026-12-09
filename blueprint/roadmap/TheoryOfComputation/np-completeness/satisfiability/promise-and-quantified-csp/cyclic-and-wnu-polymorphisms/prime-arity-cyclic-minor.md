# A cyclic polymorphism has a minor of prime arity

For a finite promise template $(\mathbb A,\mathbb B)$, the minion $\mathrm{Pol}(\mathbb A,\mathbb B)$ contains a cyclic polymorphism of some arity $n\ge 2$ if and only if it contains a cyclic polymorphism of some prime arity $p$.

## Proof

Let $f$ be cyclic of arity $n\ge 2$. The smallest divisor $p>1$ of $n$ is prime: any proper divisor of $p$ greater than one would be a smaller divisor of $n$. Write $n=mp$. Define $g(x_1,\ldots,x_p)$ by applying $f$ to $m$ consecutive copies of the block $(x_1,\ldots,x_p)$. Repeating the block only identifies arguments of $f$, so $g$ is a minor and is again a polymorphism. Rotating the block one place to the left rotates the entire repeated tuple one place to the left. Cyclicity of $f$ therefore gives $g(x_2,\ldots,x_p,x_1)=g(x_1,\ldots,x_p)$, as required. Conversely, a prime arity is itself an arity at least two.

## Depends on

- [Cyclic polymorphisms](cyclic-polymorphism.md)

## Proof depends on

- [Closure of the polymorphism minion under minors](../polymorphism-minion-of-a-promise-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, remark immediately before Theorem 1.2 in §3 and the definition of minors in §2.
