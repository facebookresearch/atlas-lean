# ATP-equivalent bookkeeping

Energy costs of pathways are often stated in ATP equivalents. This page records the counting conventions that the sources of this folder use; each pathway page states its own count, with its boundary, as notation local to that page.

**Conventions.**

- *Other nucleoside triphosphates count as ATP.* Nucleoside-diphosphate kinase transfers the terminal phosphate between nucleotides, $\mathrm{ATP}+\mathrm{NDP}=\mathrm{ADP}+\mathrm{NTP}$, so a GTP or UTP consumed or formed is counted as an ATP consumed or formed. The sources count the GTP of the citric acid cycle as interchangeable with ATP.
- *Formation of AMP counts as two.* An ATP converted to AMP and pyrophosphate is counted as two ATP equivalents; adenylate kinase, $\mathrm{ATP}+\mathrm{AMP}=2\,\mathrm{ADP}$, returns AMP to the diphosphate level at the cost of one more ATP.
- *Pyrophosphate hydrolysis counts zero.* $\mathrm{PP_i}+\mathrm{H_2O}=2\,\mathrm P_{\mathrm i}$ consumes no nucleotide, though it breaks a phosphoanhydride bond; a count of ATP equivalents and a count of phosphoanhydride bonds broken therefore differ when pyrophosphate is formed.
- *Signs.* On the pathway pages a count is stated as a cost; a pathway that forms ATP has a negative cost, a net gain.

A count in ATP equivalents is bookkeeping within a stated boundary. It is not a free-energy change, whose value depends on concentrations (see the [transformed Gibbs energy of ATP hydrolysis](atp-hydrolysis-gibbs-energy-at-stated-concentrations.md)).

## Depends on

None.

## Proof depends on

None.

## Expansion

No result is stated here. Each pathway page that uses these conventions states the resulting count explicitly and derives it from its step table.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.7.4.6, nucleoside-diphosphate kinase, ATP $+$ nucleoside diphosphate $=$ ADP $+$ nucleoside triphosphate (created 1961); EC 2.7.4.3, adenylate kinase, ATP $+$ AMP $=$ 2 ADP (created 1961); EC 3.6.1.1, inorganic diphosphatase, diphosphate $+\ \mathrm{H_2O}=$ 2 phosphate (created 1961, modified 2000 and 2018).
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition. Section 5.1 "Basics of Energy", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/05%3A_Energy/5.01%3A_Basics_of_Energy>: ATP as the primary energy source that makes the other triphosphates by NDPK, and the rapid hydrolysis of pyrophosphate in cells. Section 6.5 "Amino Acids and the Urea Cycle", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.05%3A_Amino_Acids_and_the_Urea_Cycle>: "AMP is equivalent to 2 ATP", so the urea cycle, taking in 3 ATP and producing 2 ADP and one AMP, uses 4 ATP.
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "Balance sheet": one GTP per acetyl-CoA, "interchangeable with ATP".
