# Cyclic exploration policy

For $k\ge1$ arms the action distribution after any history of
$t$ pulls is the point mass at arm $t\bmod k$. Stopping after $n$ pulls gives the exploration
history; the deployment decision is a separate function of that history.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Algorithm 20 (p. 404), lines 1–3, up to a cyclic relabeling of the arms.
