# Order of a meromorphic quotient

Let $K$ and $L$ be nontrivially normed fields, with $L$ a normed
$K$-algebra. Let $f,g:K\to L$ be meromorphic at $x\in K$. Write
$\operatorname{ord}_x$ for the order of the punctured germ. A zero of
finite multiplicity has positive order, a pole has negative order, a
holomorphic nonzero value after continuation has order zero, and a
function vanishing throughout a punctured neighbourhood of $x$ has
order $\top$.

For the pointwise quotient, with division by zero defined to give zero,

$$
\operatorname{ord}_x(f/g)=\operatorname{ord}_x f-\operatorname{ord}_x g.
$$

Here subtraction in $\mathbb Z\cup\{\top\}$ is ordinary subtraction for
two integers and gives $\top$ if either argument is $\top$, including
when both are $\top$.

## Sources

- Mathlib, [`meromorphicOrderAt_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L582-L585).
