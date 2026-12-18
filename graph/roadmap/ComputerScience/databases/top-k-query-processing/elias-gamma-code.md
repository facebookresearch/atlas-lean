# Elias gamma code

For a positive integer $x$, put $e=\lfloor\log_2 x\rfloor$ and $r=x-2^e$, so that $0\le r<2^e$. The Elias gamma codeword for $x$ is the concatenation of $e$ copies of the bit $1$, one bit $0$, and the base-two representation of $r$ in exactly $e$ bits, written most significant bit first and padded on the left with zeros as needed. When $e=0$, the final part is empty.

## Depends on

None.

## Proof depends on

None.

## Sources

- Justin Zobel and Alistair Moffat, "Inverted Files for Text Search Engines", ACM Computing Surveys 38(2), Article 6 (2006), doi:10.1145/1132956.1132959, Section 8, Parameterless Codes, p. 19.
