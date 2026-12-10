# Lemmas of prefix-free parsing

Let $w \ge 1$, let $E$ be a set of strings of length $w$
over an alphabet $\alpha$, let $T$ be a text of length $n$ over $\alpha$, and order the letters
together with the symbols $\#$ and $\dashv$ linearly, with $\#$ and $\dashv$ smaller than every
letter; strings are compared lexicographically. Let $D$, $S$ and $f$ be the dictionary, the set of
dictionary suffixes and the prefix map of $T$ for the window length $w$ and the trigger strings
$E$. Then
1. $S$ is prefix-free: if $s, s' \in S$ and $s$ is a prefix of $s'$, then $s = s'$;
2. if $s, s' \in S$ and $s < s'$, then $s x < s' x'$ for all strings $x, x'$;
3. every suffix $x$ of $\# T \dashv^w$ with $|x| > w$ has exactly one prefix in $S$, namely
   $f(x)$;
4. for such suffixes $x, x'$, if $f(x) < f(x')$ then $x < x'$;
5. let $A_i = T[i..n-1] \dashv^w$ for $i < n$ and $A_n = \# T \dashv^w$; a list
   $\sigma = (\sigma_0, \dots, \sigma_n)$ that is a permutation of $0, 1, \dots, n$ satisfies
   $A_{\sigma_0} < A_{\sigma_1} < \dots < A_{\sigma_n}$ if and only if $\sigma$ is the suffix
   array of $T \dashv$.

Moreover, every element of $D$ lies in $S$, so it is longer than $w$; at most one element of $D$
occurs at each position of $\# T \dashv^w$; and if elements $d$ and $d'$ of $D$ occur at
positions $i < i'$ of $\# T \dashv^w$ and no element of $D$ occurs strictly between, then
$i' + w = i + |d|$: the occurrence of $d'$ starts $w$ symbols before the occurrence of $d$ ends,
so the two overlap in exactly $w$ symbols.

## Sources

- C. Boucher, T. Gagie, A. Kuhnle, B. Langmead, G. Manzini and T. Mun, "Prefix-free parsing for building big BWTs", Algorithms for Molecular Biology 14 (2019), 13, Section "Theory of prefix free parsing", Lemmas 1–5.
