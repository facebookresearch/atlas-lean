# Construction and scanning time of the Aho–Corasick pattern matching machine

Let $K$ be a finite set of keywords over a fixed finite input alphabet, and let $m$ be the sum of the lengths of the
keywords. The Aho–Corasick pattern matching machine for $K$ has states $0, 1, \dots$, one for each prefix of a keyword, the
start state $0$ representing the empty word, and three functions built by Aho and Corasick's Algorithms 2 and 3:

- the *goto function* $g$, whose graph is the trie of $K$: $g(s, a)$ is the state of the prefix $ua$ when $s$ represents
  $u$ and $ua$ is a prefix of a keyword; moreover $g(0, a) = 0$ for every symbol $a$ that begins no keyword, and otherwise
  $g(s, a) = \mathrm{fail}$;
- the *failure function* $f$, which maps a state $s \ne 0$ representing $u$ to the state representing the longest proper
  suffix of $u$ that is a prefix of some keyword;
- the *output function*, which maps a state representing $u$ to the set of keywords that are suffixes of $u$.

On a text $a_1 \cdots a_n$ the machine (Algorithm 1) runs one operating cycle per position $i$: it makes failure transitions
$\mathit{state} \leftarrow f(\mathit{state})$ while $g(\mathit{state}, a_i) = \mathrm{fail}$, then the goto transition
$\mathit{state} \leftarrow g(\mathit{state}, a_i)$, and, if $\mathrm{output}(\mathit{state})$ is nonempty, prints $i$ and
$\mathrm{output}(\mathit{state})$. Then:

1. On a text of length $n$ the machine makes fewer than $2n$ state transitions.
2. With $g$ stored as a two-dimensional array, $f$ as a one-dimensional array and the emptiness of each output set
   recorded in a one-dimensional array, the non-printing part of the machine processes a text of length $n$ in $cn$ steps,
   where $c$ does not depend on the number of keywords; printing in an operating cycle takes time proportional to the sum of
   the lengths of the keywords in $\mathrm{output}(\mathit{state})$.
3. Algorithm 2, which builds $g$, runs in time linearly proportional to $m$, and Algorithm 3, which builds $f$ and completes
   the output function, can be implemented to run in time proportional to $m$, with each output set a linked list so that
   $\mathrm{output}(s) \leftarrow \mathrm{output}(s) \cup \mathrm{output}(f(s))$ takes constant time.

## Depends on

- [Pattern match at an offset](../string-matching-problem/match-at.md)

## Remarks

The source's claims beyond the statement above. Aho and Corasick prove Theorem 3, the bound for Algorithm 2, with
"PROOF. Straightforward." (Sec. 5, p. 338). They also show how to replace the goto and failure functions by the next move
function $\delta$ of a deterministic finite automaton, with which "Algorithm 1 makes exactly one state transition per input
character", and state that "The time taken by Algorithm 4 is linearly proportional to the size of the keyword set"
(Sec. 6, p. 338).

## Sources

- A. V. Aho and M. J. Corasick, "Efficient string matching: an aid to bibliographic search", *Communications of the ACM* 18(6) (1975), 333–340, <https://doi.org/10.1145/360825.360855>, read in the scanned copy <https://cr.yp.to/bib/1975/aho.pdf>: Sec. 2 (the goto, failure and output functions, and Algorithm 1), pp. 333–334; Sec. 3 (Algorithms 2 and 3), pp. 335–336;
  Sec. 4, Lemmas 1 and 2, pp. 336–337; and Sec. 5, Theorems 2–4 and the discussion of representations and printing,
  pp. 337–338.
