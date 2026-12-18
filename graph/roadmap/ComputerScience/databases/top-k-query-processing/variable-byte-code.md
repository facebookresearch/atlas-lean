# Variable byte code

The variable byte code maps each integer $n \ge 0$ to a nonempty sequence of bytes. Write $n$ in base $128$ with the fewest digits,
$n = \sum_{i=0}^{k-1} a_i\, 128^i$ with $k \ge 1$, $0 \le a_i < 128$, and $a_{k-1} \ne 0$ unless $k = 1$. The codeword of $n$ is the sequence of
$k$ bytes whose $j$-th byte, for $j = 1, \dots, k$, holds the digit $a_{k-j}$ in binary in its seven low-order bits, and whose leading bit, the
continuation bit, is $1$ for the last byte ($j = k$) and $0$ for the others. Read as a bit string, the codeword of $n$ has $8k$ bits.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 5.3.1 (variable byte encoding: the last seven bits of each byte are payload, the first bit is a continuation bit set to 1 for the last byte of the codeword and to 0 otherwise, and decoding concatenates the seven-bit parts; Table 5.4 gives examples such as 824 encoded as 00000110 10111000). <https://nlp.stanford.edu/IR-book/html/htmledition/variable-byte-codes-1.html>
