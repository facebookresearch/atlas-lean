# Work tape ribbon in Mobile Ambients

Let $u$ and $v$ be finite digit words, either of which may be empty. Use the same names, cleanup instruction $I_{\mathrm{clean}}$, and extension code $D_{\mathrm{ext}}$ as for the growing ribbon. The work ribbon is the one-slot process context

$$
R_{u,v}[X]=\mathsf{ribbon\_left}\bigl[I_{\mathrm{clean}}\mid W_u\bigl[X\mid W_v[\mathsf{ext}[D_{\mathrm{ext}}]]\bigr]\bigr].
$$

The cleanup instruction and the tape both sit inside $\mathsf{ribbon\_left}$. The slot $X$ is at the end of the prefix context, in parallel with the suffix context. The suffix ends in the dead extensor $\mathsf{ext}[D_{\mathrm{ext}}]$, which has neither a coin ambient nor the branch that sends the start message.

## Depends on

- [Syntax of public asynchronous Mobile Ambients](public-mobile-ambient-syntax.md)
- [Encoding a binary word as nested ambient cells](ambient-word-context.md)
- [Growing tape ribbon in Mobile Ambients](ambient-growing-ribbon.md)

## Proof depends on

None.

## Sources

- Daniel Hirschkoff, Étienne Lozes and Davide Sangiorgi, "Separability in the Ambient Logic", Logical Methods in Computer Science 4(3), 2008, doi:10.2168/LMCS-4(3:4)2008, arXiv:0806.3849v2, Section 6.1, "Ribbon Extensor" and "Ribbons", p. 34; proof of Lemma 6.13, p. 41.
