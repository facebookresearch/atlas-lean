# Encoding a binary word as nested ambient cells

Fix four distinct names $\mathsf{tt}$, $\mathsf{ff}$, $\mathsf{cell}$, and $\mathsf{wo}$. A digit is either $\mathsf{tt}$ or $\mathsf{ff}$, and a word is a finite sequence of digits. For a digit $d$, the cell context with slot filled by $X$ is

$$
C_d[X]=\mathsf{cell}[d[\mathbf{0}]\mid !(\mathsf{open}\,\mathsf{wo}.\mathbf{0})\mid X].
$$

For a word $w=d_1\cdots d_r$ of length $r\ge 1$, define the word context by $W_w[X]=C_{d_1}[C_{d_2}[\cdots C_{d_r}[X]\cdots]]$, with the first digit in the outermost cell. For the empty word $\varepsilon$, set $W_{\varepsilon}[X]=X$.

## Depends on

- [Syntax of public asynchronous Mobile Ambients](public-mobile-ambient-syntax.md)

## Proof depends on

None.

## Sources

- Daniel Hirschkoff, Étienne Lozes and Davide Sangiorgi, "Separability in the Ambient Logic", Logical Methods in Computer Science 4(3), 2008, doi:10.2168/LMCS-4(3:4)2008, arXiv:0806.3849v2, Section 6.1, "Cells and Words", p. 34.
