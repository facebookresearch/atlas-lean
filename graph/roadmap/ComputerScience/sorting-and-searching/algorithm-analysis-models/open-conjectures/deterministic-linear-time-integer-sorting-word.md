# Deterministic linear-time sorting of word-size integers

Does there exist a deterministic algorithm that sorts every list of $n$ integers, each fitting in one machine word of $w \ge \log_2 n$ bits, in $O(n)$ time on the word RAM, uniformly over all word sizes? The fastest deterministic algorithm in the cited sources takes $O(n\log\log n)$ time.

**Model.** A word RAM with word length $w$: memory consists of $w$-bit cells addressed by words, and each step reads or writes one cell or applies one of addition, subtraction, multiplication, bitwise Boolean operations, shifts and comparisons to words, at unit cost. The word length satisfies $w \ge \lceil \log_2 n \rceil$, so that the input can be addressed; no upper bound on $w$ is imposed.

**Problem.** The input is $x_1, \dots, x_n \in \{0, 1, \dots, 2^w - 1\}$ in consecutive cells, with $n \ge 1$ and repetitions allowed. The output is the same multiset in nondecreasing order.

**Question.** Is there a deterministic algorithm $A$ and a constant $C$ such that for every $n \ge 1$, every $w \ge \lceil \log_2 n \rceil$ and every input, $A$ sorts the input within $Cn$ steps? Space is limited only by the time bound.

## Depends on

- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

None.

## What would settle it

- A positive answer: a deterministic algorithm with a proved $O(n)$ bound valid for all $w \ge \log_2 n$ simultaneously, with the constant independent of $w$.
- A negative answer: a proof that for some range of word lengths every deterministic word-RAM algorithm with this instruction set needs $\omega(n)$ steps on some input.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Radix sort runs in linear time when $w = O(\log n)$. Andersson, Hagerup, Nilsson and Raman sort in linear expected time by a randomized algorithm when $w \ge (\log n)^{2+\varepsilon}$ for a fixed $\varepsilon > 0$, and ask whether linear-time sorting is possible in general. Han sorts deterministically in $O(n\log\log n)$ time and linear space, and Han and Thorup sort in $O(n\sqrt{\log\log n})$ expected time and linear space by a randomized algorithm. No superlinear lower bound is known in this model.

## Sources

- A. Andersson, T. Hagerup, S. Nilsson and R. Raman, "Sorting in linear time?", Journal of Computer and System Sciences 57(1) (1998) 74–93; [author's abstract page](https://user.it.uu.se/~arneande/abs/sortlin.html).
- Y. Han, "Deterministic sorting in $O(n\log\log n)$ time and linear space", Journal of Algorithms 50(1) (2004) 96–105, [doi:10.1016/j.jalgor.2003.09.001](https://doi.org/10.1016/j.jalgor.2003.09.001).
- Y. Han and M. Thorup, "Integer sorting in $O(n\sqrt{\log\log n})$ expected time and linear space", Proceedings of the 43rd IEEE Symposium on Foundations of Computer Science (2002) 135–144.
