# Error Distributions

Enumerate the vectors of $p$ natural error counts with budget $k$. With no parts, return the
single empty vector. Otherwise choose the first count $a$ with $0 \le a \le k$ and enumerate the
tail with budget $k - a$. Source: Renders, Marchal and Fostier (2021), Introduction, error
distributions; the remaining-budget recursion is given here.
