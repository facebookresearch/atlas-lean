# Three queries with independent coordinate flips

Let $f$ assign a real number to each point of the $n$-dimensional sign cube and take
$0\le p\le1$. Sample $x$ and $y$ independently and uniformly. Starting from their coordinatewise
product, flip each coordinate independently with probability $p$ to obtain $z$. Accept when
$f(x)f(y)=f(z)$. The expression sums the indicator using the product of the individual keep
and flip probabilities; on this cube a true bit denotes $+1$.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §19.3, Lemma 19.12, p. 392, <https://theory.cs.princeton.edu/complexity/book.pdf>, for the sign-valued test at small positive noise. The acceptance expression here allows real tables and all flip probabilities.
