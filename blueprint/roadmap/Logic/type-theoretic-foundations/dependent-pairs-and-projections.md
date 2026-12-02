# Dependent pairs and projections

Given $A:\mathcal U$ and a family $B:A\to\mathcal U$, the dependent sum $\sum_{x:A} B(x)$ is a type in $\mathcal U$. Its pairs are formed from $a:A$ and $b:B(a)$. For $z:\sum_{x:A}B(x)$, the projections have types $\mathsf{pr}_1(z):A$ and $\mathsf{pr}_2(z):B(\mathsf{pr}_1(z))$.

On an introduced pair, the projections compute judgmentally to $a$ and $b$, respectively. The second projection does not have a single fixed codomain unless the family is constant.

## Depends on

- [Dependent functions and application](dependent-functions-and-application.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*, first edition (2013), [book](https://homotopytypetheory.org/book/), §1.6, dependent sums and their projections.
