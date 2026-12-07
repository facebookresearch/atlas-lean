# Geometry and hydrogen bonds of the α helix

In an ideal α helix with 3.6 residues per turn and 5.4 Å per turn, each residue adds a rise of 1.5 Å and a turn of 100°. The pattern repeats after 18 residues, which make 5 turns; residues 3, 4 and 7 apart lie closest together on the same face; and a helix of $n\ge5$ residues whose C=O groups bond to the N–H groups four residues along has exactly $n-4$ backbone hydrogen bonds.

**Setting.** An *ideal α helix* of $n\ge1$ residues, numbered $1,\dots,n$ from the N-terminus, has $p=3.6$ residues per turn and a pitch, the distance along the axis per turn, of $P=5.4$ Å. Residue $i$ sits at height $(i-1)\,P/p$ along the axis and at angle $(i-1)\cdot360^\circ/p$ around it. The *angular separation* of residues $i$ and $i+j$ is the distance from $j\cdot360^\circ/p$ to the nearest multiple of $360^\circ$, a number in $[0^\circ,180^\circ]$. The backbone hydrogen bonds are exactly the bonds from the C=O group of residue $i$ to the N–H group of residue $i+4$, one for each $i$ with $1\le i$ and $i+4\le n$.

**Statement.**

1. The rise per residue is $P/p=1.5$ Å and the turn per residue is $360^\circ/p=100^\circ$. Residues $1$ and $n$ are $1.5\,(n-1)$ Å apart along the axis.
2. Residues $i$ and $i+m$, $m\ge1$, are at the same angle exactly when $18$ divides $m$. So the helix repeats every 18 residues, in 5 turns, and in no shorter stretch.
3. The angular separation of residues $i$ and $i+j$ for $j=1,\dots,7$ is $100^\circ,160^\circ,60^\circ,40^\circ,140^\circ,120^\circ,20^\circ$. Among $j=1,\dots,7$ the three smallest are at $j=7$, $j=4$ and $j=3$.
4. A helix of $n\ge5$ residues has exactly $n-4$ backbone hydrogen bonds, and none if $n\le4$. The N–H groups of residues $1$ to $4$ and the C=O groups of residues $n-3$ to $n$ have no partner within the helix; every other residue's N–H and C=O groups are each in exactly one bond.

## Context

Protein structure. The first source gives the 3.6 residues per turn, the 5.4 Å per turn and the hydrogen bonds between N–H and C=O groups four residues apart. Items 1–4 are computed here from those numbers and are not quoted from the sources. Item 3 is why residues three and four apart, and seven apart, line up along one face of a helix, as drawn on a helical wheel. The page treats an ideal, straight helix: it says nothing about which amino acids form or break helices, about bent or distorted helices, or about the 3₁₀ and π helices.

## Expansion

*Derivation.* Item 1: $5.4/3.6=1.5$ and $360/3.6=100$; residue $n$ is at height $1.5\,(n-1)$ Å and residue 1 at height 0. Item 2: residues $i$ and $i+m$ differ in angle by $100m$ degrees, and $100m=360k$ for an integer $k$ exactly when $5m=18k$; since $5$ and $18$ have no common factor, this happens exactly when $18$ divides $m$; and $18$ residues give $18\times100^\circ=1800^\circ$, which is $5$ turns. Item 3: $100j$ for $j=1,\dots,7$ is $100,200,300,400,500,600,700$ degrees, whose distances to the nearest multiple of $360$ are $100,160,60,40,140,120,20$. Item 4: the bonds are indexed by the $i$ with $1\le i\le n-4$, which number $n-4$ when $n\ge5$ and $0$ otherwise. Residue $i$'s C=O group is bonded exactly when $i\le n-4$ and its N–H group exactly when $i-4\ge1$, each to one partner.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.9, "Protein Structure", <https://openstax.org/books/organic-chemistry/pages/26-9-protein-structure>: each turn of the α helix contains 3.6 amino acid residues, with a distance between coils of 540 pm, or 5.4 Å, and the structure is held by hydrogen bonds between N–H and C=O groups four residues away.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 2, "Protein Structure", Section III.A, "α-Helix" (subsections "Hydrogen bonds" and "Amino acids per turn").
