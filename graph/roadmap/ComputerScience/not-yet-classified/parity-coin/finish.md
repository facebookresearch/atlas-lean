# Verified opening of the committed-parity coin

After public message $(y,r)$ and challenge $b$, an opening $x$ yields $b$ XOR the parity of the
coordinatewise products of $x$ and $r$ only when the public function sends $x$ to $y$. An absent
or inconsistent opening yields no coin. In an honest transcript $y$ is the image of $x$.

## Sources

- Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's image check and XOR; absence of an opening is explicitly represented rather than counted as a bit.
