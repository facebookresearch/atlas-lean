# P/O ratio from proton stoichiometry

Under tight coupling, the P/O ratio of a donor is the number of protons pumped per electron pair from that donor divided by the number of protons used per ATP made available outside the matrix. With ten protons for NADH, six for succinate and four per ATP this gives the reference values $2.5$ and $1.5$; with the eight-subunit rotor ring of animal mitochondria it gives about $2.7$ and $1.6$.

**Setting.** For an electron donor $D$ oxidized by a respiring mitochondrial preparation at steady state, let $n_D>0$ be the number of protons translocated from the matrix per electron pair passed from $D$ to oxygen, and $h=h_{\mathrm s}+h_{\mathrm t}>0$ the number of protons that re-enter the matrix per ATP made available outside it: $h_{\mathrm s}$ through ATP synthase and $h_{\mathrm t}$ with the exchange of internal ATP for external ADP and the uptake of phosphate. Assume tight coupling: every translocated proton re-enters through synthesis and this transport, none by leak. The [P/O ratio](p-o-ratio.md) counts ATP made available outside the matrix.

**Statement.**

$$
\mathrm{P/O}(D)=\frac{n_D}{h}.
$$

1. With $n_{\mathrm{NADH}}=10$, $n_{\mathrm{succinate}}=6$, $h_{\mathrm s}=3$ and $h_{\mathrm t}=1$: $\mathrm{P/O}=2.5$ for NADH and $1.5$ for succinate.
2. With eight protons per rotor turn and three ATP per turn, $h_{\mathrm s}=8/3$, and $h_{\mathrm t}=1$: $\mathrm{P/O}=30/11\approx2.7$ for NADH and $18/11\approx1.6$ for succinate.

The parameter values are conventions taken from the sources, not molecule counts that a cell must achieve. Protons that leak back into the matrix make no ATP and fall outside the tight-coupling hypothesis.

## Depends on

- [P/O ratio](p-o-ratio.md)

## Proof depends on

- [P/O ratio](p-o-ratio.md)

## Expansion

*Source status.* Both sources compute the P/O ratio this way, as protons pumped per electron pair divided by protons per ATP including the transport proton; the values in parts 1 and 2 are theirs.

*Arithmetic.* Per electron pair $n_D$ protons leave the matrix and, under tight coupling, all re-enter through synthesis and transport, delivering $n_D/h$ ATP; one electron pair reduces one oxygen atom, so this is the P/O ratio. Parts 1 and 2: $10/4$, $6/4$, $10/(11/3)$, $6/(11/3)$.

## Sources

- I. N. Watt, M. G. Montgomery, M. J. Runswick, A. G. W. Leslie and J. E. Walker, *Bioenergetic cost of making an adenosine triphosphate molecule in animal mitochondria*, Proceedings of the National Academy of Sciences of the USA 107 (2010) 16823–16827, <https://doi.org/10.1073/pnas.1011099107>, section "Bioenergetic Implications": eight protons per 360° rotation producing three ATP, a cost of $2.7$ protons per ATP, one more proton for the ATP/ADP exchange and phosphate symport "to provide ATP to the cellular cytoplasm", ten and six protons pumped per two electrons from NADH and succinate, P/O $10/3.7$ and $6/3.7$, about $2.7$ and $1.6$, close to the experimental $2.5$ and $1.5$, and larger rotor rings elsewhere.
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, sections on the electron transport chain and "Final balance sheets": complexes I, III and IV release 4, 4 and 2 protons into the intermembrane space; roughly four protons per ATP, about three through ATP synthase and one for nucleotide transport; 1 NADH gives 2.5 ATP and 1 FADH₂ 1.5; values differ between textbooks with these choices and with c-ring size.
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 5.2 "Electron Transport and Oxidative Phosphorylation", subsections "Tight coupling" and on phosphate import, <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/05%3A_Energy/5.2%3A_Electron_Transport_and_Oxidative_Phosphorylation>: tight coupling with an inner membrane impermeable to protons; uncouplers let protons leak back so that electron transport is no longer linked to ATP synthesis; phosphate imported with a proton.
