# Substring extraction in SMT-LIB strings

In the SMT-LIB Unicode Strings theory, a string is a finite word of code points from the theory's alphabet (planes 0 through 2). Its length counts code points, not UTF-8 bytes. For a word $w$ of length $m$ and integers $i,n$, `str.substr` returns the contiguous word beginning at zero-based offset $i$ of length $\min(n,m-i)$ if $0\le i<m$ and $n>0$. Otherwise it returns the empty word.

Equivalently, in the nonempty case write $w=uvw'$ with $|u|=i$ and $|v|=\min(n,m-i)$; the result is $v$. `str.at` is the case $n=1$, so a negative or past-the-end index does not raise an exception. For example, taking length five at offset one of `"cat"` yields `"at"`.

## Depends on

- [String term over variables](string-constraints-syntax-and-semantics/term.md)

## Proof depends on

None.

## Sources

- C. Tinelli, C. Barrett and P. Fontaine, [SMT-LIB Unicode Strings theory](https://smt-lib.org/theories-UnicodeStrings.shtml), SMT-LIB 2.7, theory revision 2025-12-03, semantic clauses for `str.substr` and `str.at`.
