# The search problem Avoid lies in TFΣ2P

This page asks where the range avoidance problem, which is finding a string that a stretching circuit misses, sits among the total search problems of the polynomial hierarchy. It compares Avoid with the class of total problems whose solutions are checked with one universal quantifier.

For a Boolean circuit $C:\{0,1\}^n\to\{0,1\}^m$ with $n$ input wires and $m$ output wires, $\mathrm{Im}(C)=\{C(w):w\in\{0,1\}^n\}$ is its image. Avoid is the search problem whose input is such a circuit $C$ with $m>n$ and whose solutions are the strings $y\in\{0,1\}^m$ with $y\notin\mathrm{Im}(C)$. Since $m$ is at most the size of $C$, every solution has length polynomial in the input.

$\mathrm{coNP}$ is the first universal level of the polynomial hierarchy. It consists of the predicates of the form "$M(u,z)$ accepts for every $z$ of length polynomial in $|u|$", where $M$ is a polynomial-time Turing machine and $|u|$ is the length of the string $u$. $\Sigma_2\mathrm{P}$, the $\Sigma_2$ in the class name below, is the second existential level of the polynomial hierarchy: the languages of the form $\{x:\exists y\,\forall z\;M(x,y,z)\text{ accepts}\}$, where $y$ and $z$ range over strings of length polynomial in $|x|$ and $M$ is a polynomial-time Turing machine. $\mathrm{TF}\Sigma_2\mathrm{P}$ (total functions in $\Sigma_2\mathrm{P}$) is the class of search problems $\Pi$ for which there are a polynomial $p$ and a polynomial-time Turing machine $M$ such that every input $x$ has a solution $y$ with $|y|\le p(|x|)$, and $(x,y)\in\Pi$ holds if and only if $M(x,y,z)$ accepts for every $z\in\{0,1\}^{p(|x|)}$. Here $\{0,1\}^{k}$ is the set of binary strings of length $k$.

**Proposition.** Avoid is in $\mathrm{TF}\Sigma_2\mathrm{P}$. It is total, because a map $\{0,1\}^n\to\{0,1\}^m$ with $m>n$ is not surjective, and checking $y\notin\mathrm{Im}(C)$ is a $\mathrm{coNP}$ question, namely whether $C(w)\neq y$ for every $w\in\{0,1\}^n$. Consequently $\mathrm{APEPP}\subseteq\mathrm{TF}\Sigma_2\mathrm{P}$, in the sense of the source, which describes [APEPP](the-explicit-construction-class-apepp.md) as consisting "of the $\Sigma^{\mathrm P}_2$ total search problems whose totality follows from the 'Abundant Empty Pigeonhole Principle'".

## Expansion

The containment is a statement about the class as the source scopes it: under the reduction definition of APEPP alone, a problem's own solution relation need not be decidable in $\mathrm{coNP}$, so $\mathrm{APEPP}\subseteq\mathrm{TF}\Sigma_2\mathrm{P}$ holds for the APEPP problems that are themselves $\mathrm{TF}\Sigma_2\mathrm{P}$ search problems, or up to the polynomial-time reductions to Avoid that define the class.

## Depends on

- [The range avoidance problem Avoid and its restriction C-Avoid to a circuit class](range-avoidance-problem.md)
- [The total function class TFΣ2P](the-total-function-class-tf-2p.md)
- [The explicit-construction class APEPP](the-explicit-construction-class-apepp.md)
- [The universal levels of the polynomial hierarchy](../../time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [The range avoidance problem Avoid and its restriction C-Avoid to a circuit class](range-avoidance-problem.md)
- [The universal levels of the polynomial hierarchy](../../time-and-space-complexity-classes/pi-k.md)
- [The total function class TFΣ2P](the-total-function-class-tf-2p.md)

## Sources

- Oliver Korten, "The Hardest Explicit Construction", FOCS (2021), arXiv:2106.00875. Section 1 (Introduction), the description of APEPP; Section 2 (Definitions), Observation (Empty $\in\mathrm{TF}\Sigma_2^{\mathrm P}$).
