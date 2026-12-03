# Linking number of a closed circular DNA

The linking number of a covalently closed double-stranded DNA is always the sum of its twist and its writhe, $\mathrm{Lk}=\mathrm{Tw}+\mathrm{Wr}$. So if the molecule is deformed without breaking a strand, a change in twist is matched by an equal and opposite change in writhe. The relaxed reference value is $\mathrm{Lk}_0\approx N/h$ for $N$ base pairs and helical repeat $h$, and the supercoiling of a molecule is $\Delta\mathrm{Lk}=\mathrm{Lk}-\mathrm{Lk}_0$.

**Setting.** A closed circular DNA of $N$ base pairs. Its *linking number* $\mathrm{Lk}$ is the algebraic number of times one strand links the other, an integer that is positive for a right-handed helix and fixed as long as no strand is broken. Its *twist* $\mathrm{Tw}$ is the sum of the twist angles between consecutive base pairs, in units of $360^\circ$ rotations, and its *writhe* $\mathrm{Wr}$ measures how the helix axis crosses itself (the crossing score of a given view depends on the viewing direction); neither is an integer in general. The *helical repeat* $h$ is the number of base pairs per turn of the torsionally relaxed molecule, and is not universal: it varies with the sequence, the temperature and the solutes. The *relaxed twist* is $\mathrm{Tw}_0=N/h$, the *relaxed writhe* $\mathrm{Wr}_0$ is the time-averaged writhe of the nicked molecule, taken as $0$ below (it is usually close to $0$), and $\mathrm{Lk}_0=\mathrm{Tw}_0+\mathrm{Wr}_0$.

**Statement.**

1. $\mathrm{Lk}=\mathrm{Tw}+\mathrm{Wr}$.
2. If the molecule is deformed without breaking a strand, $\mathrm{Lk}$ is unchanged, so $\Delta\mathrm{Tw}=-\Delta\mathrm{Wr}$.
3. With $\mathrm{Wr}_0=0$, $\mathrm{Lk}_0=N/h$ and $\Delta\mathrm{Lk}=\mathrm{Lk}-N/h$. Two molecules with the same $N$, the same sequence and the same $h$ have values of $\Delta\mathrm{Lk}$ that differ by integers.

For example, with $N=80$ and $h=10$, $\mathrm{Lk}_0=8$. A relaxed closed molecule has $\mathrm{Lk}=\mathrm{Tw}=8$ and $\mathrm{Wr}=0$. A molecule with $\mathrm{Lk}=7$ has $\Delta\mathrm{Lk}=-1$; if the whole deficit is taken up by twist, then $\mathrm{Tw}=7$ and the helical repeat of that molecule is $80/7\approx11.43$ base pairs per turn.

## Context

Undergraduate biochemistry. The page records the bookkeeping behind the supercoiling of circular DNA such as plasmids: the linking number is a topological invariant and the sum of two geometric quantities, so a molecule with a given $\mathrm{Lk}$ can partition it between twist and writhe. It does not say how a particular molecule partitions $\mathrm{Lk}$, what supercoiling a cell maintains, or which enzymes change $\mathrm{Lk}$. The source's schematic molecule has $\mathrm{Lk}=\mathrm{Tw}=8$ at $10$ base pairs per turn; the length $N=80$ is not printed there but is implied by $\mathrm{Lk}_0=N/h$, and $80/7$ agrees with the printed $11.43$. The page does not state a helical repeat for any real DNA. The helix forms and their numbers of base pairs per turn are on the [helix forms page](a-b-and-z-dna-helix-forms.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 is the formula of the source and is not proved here. Item 2 follows from item 1: $\mathrm{Lk}$ is constant when no strand is broken, so $\Delta\mathrm{Tw}+\Delta\mathrm{Wr}=0$. Item 3: by the setting $\mathrm{Lk}_0=N/h+\mathrm{Wr}_0$ with $\mathrm{Wr}_0=0$, and $\Delta\mathrm{Lk}$ is defined as the difference. For two molecules with the same $N$, sequence and conditions, $N/h$ is the same number, so $\Delta\mathrm{Lk}_1-\Delta\mathrm{Lk}_2=\mathrm{Lk}_1-\mathrm{Lk}_2$, a difference of integers. The source calls such molecules, which differ only in $\mathrm{Lk}$, topoisomers, and notes that they can be separated by gel electrophoresis, which measures the difference of linking numbers between topoisomers rather than $\mathrm{Lk}$ itself.

## Sources

- G. Witz and A. Stasiak, "DNA supercoiling and its role in DNA decatenation and unknotting", *Nucleic Acids Research* 38 (2010) 2119–2133, <https://doi.org/10.1093/nar/gkp1161>, open-access text read through Europe PMC (PMC2853108): section "DNA supercoiling", the formula $\mathrm{Lk}=\mathrm{Tw}+\mathrm{Wr}$ for any covalently closed DNA molecule and the statement that under continuous deformation $\mathrm{Lk}$ stays constant while $\mathrm{Tw}$ and $\mathrm{Wr}$ change with constant sum; $\Delta\mathrm{Lk}=\mathrm{Lk}-\mathrm{Lk}_0$, with $\mathrm{Lk}_0$ the sum of the time-averaged twist and writhe of the nicked form; $\mathrm{Tw}_0=N/h$, that $h$ varies with sequence, temperature and solutes, and that $\mathrm{Wr}_0$ is usually close to zero; the definition of twist as the sum of twist angles between consecutive base pairs in units of $360^\circ$; the topological sign convention that crossings in a right-handed helix are positive; and Figure 2, the schematic relaxed molecule with $\mathrm{Lk}=\mathrm{Tw}=8$, $\mathrm{Wr}=0$ and $10$ base pairs per turn, and the example with $\mathrm{Tw}=7$ and a helical repeat of $11.43$ base pairs per turn.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 30, "DNA Structure, Replication, and Repair", the replication-fork subsection "Solving the problem of supercoils": overwinding and underwinding as positive and negative supercoiling.
