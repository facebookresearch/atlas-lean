# Slender languages

**Definition.** Let $\Sigma$ be an alphabet, a set of letters that need not be finite, and $L \subseteq \Sigma^*$ a language. For $n \ge 0$ let $f_L(n)$ be the number of words of length $n$ in $L$, counted as $\infty$ when there are infinitely many. The language $L$ is *slender* if there is an integer $k \ge 1$ such that $f_L(n) \le k$ for all $n \ge 0$.

## Remarks

In the source an alphabet is a finite set, so each $f_L(n)$ is a natural number. For $k \ge 1$ the source calls $L$ *$k$-slender* if $f_L(n) \le k$ for all $n$, *thin* if it is $1$-slender, and *slender* if it is $k$-slender for some $k$; the statement unfolds this definition of slenderness. Over an infinite alphabet a length may carry infinitely many words of $L$, and counting them as $\infty$ keeps such a language from being slender.

A language $L \subseteq \Sigma^*$ is *letter-bounded* if $L \subseteq a_1^* \cdots a_r^*$ for some letters $a_1, \dots, a_r$, not necessarily distinct.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Section 2 (Basic Terminology and Notation): the counting function $f_L$, $k$-slender, thin and slender languages, and bounded and letter-bounded languages.
