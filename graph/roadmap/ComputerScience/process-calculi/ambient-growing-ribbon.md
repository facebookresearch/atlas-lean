# Growing tape ribbon in Mobile Ambients

Fix names $\mathsf{coin}$, $\mathsf{newcell}$, $\mathsf{ext}$, $\mathsf{msg}$, $\mathsf{ribbon\_left}$, $\mathsf{start}$, $\mathsf{TM}$, $\mathsf{cleaner}$, and $\mathsf{runclean}$, all distinct from one another and from the four names in the word context. Write the extension and start-message processes as

$$
\begin{aligned}
D_{\mathrm{ext}} &={!(\mathsf{open}\,\mathsf{coin}.\mathsf{open}\,\mathsf{newcell}.\mathsf{in}\,\mathsf{cell}.\mathsf{coin}[\mathbf{0}])} \\
&\quad\mid !\bigl(\mathsf{newcell}[C_{\mathsf{ff}}[\mathsf{out}\,\mathsf{ext}.\mathbf{0}]]\bigr), \\
S &= \mathsf{msg}\bigl[(\mathsf{out}\,\mathsf{ext}.!(\mathsf{out}\,\mathsf{cell}.\mathbf{0})) \\
&\qquad\mid (\mathsf{out}\,\mathsf{ribbon\_left}.\mathsf{start}[\mathsf{in}\,\mathsf{TM}.\mathbf{0}])\bigr].
\end{aligned}
$$

Write the cleanup instruction as

$$
\begin{aligned}
D_{\mathrm{clean}} &= ! (\mathsf{open}\,\mathsf{ff}.\mathbf{0})\mid ! (\mathsf{open}\,\mathsf{tt}.\mathbf{0})\mid ! (\mathsf{open}\,\mathsf{cell}.\mathbf{0})\mid ! (\mathsf{open}\,\mathsf{wo}.\mathbf{0}), \\
I_{\mathrm{clean}} &= (\mathsf{open}\,\mathsf{cleaner}.\mathsf{open}\,\mathsf{runclean}.\mathbf{0})\mid \mathsf{runclean}[D_{\mathrm{clean}}].
\end{aligned}
$$

For any finite digit word $w$, including the empty word, its growing ribbon is

$$
G(w)=\mathsf{ribbon\_left}\bigl[I_{\mathrm{clean}}\mid W_w[\mathsf{ext}[\mathsf{coin}[\mathbf{0}]\mid D_{\mathrm{ext}}\mid \mathsf{open}\,\mathsf{coin}.S]]\bigr].
$$

## Depends on

- [Syntax of public asynchronous Mobile Ambients](public-mobile-ambient-syntax.md)
- [Encoding a binary word as nested ambient cells](ambient-word-context.md)

## Proof depends on

None.

## Sources

- Daniel Hirschkoff, Étienne Lozes and Davide Sangiorgi, "Separability in the Ambient Logic", Logical Methods in Computer Science 4(3), 2008, doi:10.2168/LMCS-4(3:4)2008, arXiv:0806.3849v2, Section 6.1, "Ribbon Extensor" and "Ribbons", p. 34.
