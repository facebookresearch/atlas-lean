# Amir–Lewenstein–Porat k-mismatch matching

Amir, Lewenstein and Porat find all text positions where a pattern of length $m$ matches with at most $k$ mismatches in $O(n\sqrt{k \log k})$ time, combining periodicity-based marking with convolutions computed by the fast Fourier transform.

**Theorem (Amir, Lewenstein and Porat, 2004).** Let $T = t_1 \cdots t_n$ be a text and $P = p_1 \cdots p_m$ a pattern over an alphabet of integers in $\{0, 1, \dots, n^{c}\}$ for a constant $c$, with $1 \le m \le n$, and let $k$ be an integer with $2 \le k \le m$. For $1 \le i \le n - m + 1$ let $\mathrm{ham}(i) = |\{ j \in \{1, \dots, m\} : p_j \ne t_{i + j - 1} \}|$. There is a deterministic algorithm on the word RAM with words of $\Theta(\log n)$ bits that outputs all positions $i$ with $\mathrm{ham}(i) \le k$ in

$$
O\big(n \sqrt{k \log k}\big)
$$

worst-case time. A second algorithm solves the same problem in $O((n + n k^3/m) \log k)$ time.

## Expansion

First the alphabet is replaced by ranks: the symbols of $P$ are sorted by radix sort on $O(\log n)$-bit keys and each text symbol is mapped to its rank among pattern symbols or to a fresh symbol, in $O(n + m)$ time; convolutions of $0/1$ vectors of length $L$ are computed exactly on the word RAM in $O(L \log L)$ time (for instance by a number-theoretic transform modulo a prime of $O(\log n)$ bits, or by a complex FFT with sufficient precision). The text is cut into $O(n/m)$ overlapping windows of length $2m$, which does not change the per-symbol bounds below.

Fix a threshold $f \ge 1$ and call a symbol frequent if it occurs at least $f$ times in $P$. *Case A: at least $2k/f$ frequent symbols.* Choose $\lceil 2k/f \rceil$ frequent symbols and $f$ occurrences of each in $P$, about $2k$ marked positions, and let each text symbol vote for the at most $f$ alignments in which it meets a marked occurrence of itself; this costs $O(nf)$. An alignment with at most $k$ mismatches agrees with at least $k$ marked positions, so it receives at least $k$ votes; since there are at most $nf$ votes, at most $nf/k$ alignments survive, and each is verified in $O(k)$ time by $k + 1$ constant-time longest-common-extension queries, $O(nf)$ in total. *Case B: fewer than $2k/f$ frequent symbols.* For each frequent symbol one convolution per window counts its matches at all alignments, $O(n \log m)$ per symbol and $O((k/f)\, n \log m)$ in total, and each occurrence of an infrequent symbol in the text votes for its fewer than $f$ matching alignments, $O(nf)$. With $f = \lceil \sqrt{k \log_2 m}\, \rceil$ both cases cost $O(n \sqrt{k \log m})$. If $m \le k^{3}$, then $\log m \le 3 \log k$ and this is $O(n\sqrt{k \log k})$. If $m > k^{3}$, the second algorithm of the theorem runs in $O((n + nk^{3}/m)\log k) = O(n \log k) \subseteq O(n\sqrt{k\log k})$. Running the appropriate algorithm gives the stated bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Exact match counting for one symbol at all alignments by a convolution of indicator vectors, in $O(L \log L)$ word operations.
- Longest-common-extension queries in $O(1)$ after linear preprocessing (suffix trees over integer alphabets with lowest common ancestors), giving $O(k)$-time verification of one alignment.
- The marking (voting) lemma and the bound on the number of surviving candidate alignments.
- The second, $O((n + nk^{3}/m)\log k)$ algorithm, used when $m > k^{3}$.

## Depends on

- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)
- [Cost bound for FFT linear convolution](../../algebraic-and-numerical-algorithms/fast-fourier-transform/fft-linear-time-le.md)

## Sources

- A. Amir, M. Lewenstein and E. Porat, "Faster algorithms for string matching with k mismatches", Journal of Algorithms 50(2) (2004), 257–275, [https://doi.org/10.1016/s0196-6774(03)00097-x](https://doi.org/10.1016/s0196-6774(03)00097-x) (main theorems giving the $O(n\sqrt{k \log k})$ and $O((n + nk^3/m)\log k)$ algorithms, stated in Section 1; the marking and convolution analysis in the body).
