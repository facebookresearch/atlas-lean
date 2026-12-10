# Parameter-free Knudsen–Hein motif mean relations

This page is about the Knudsen–Hein stochastic context-free grammar for RNA secondary structures. It asks which relations between the expected numbers of bulges, interior loops, hairpins, multiloops and helices in a random structure with $n$ nucleotides stay the same for every choice of the rule probabilities.

**Model.** The Knudsen–Hein stochastic context-free grammar (used by the Pfold RNA structure predictor) generates secondary structures by the rules

$$S\to LS\ (p_1)\mid L\ (q_1),\qquad L\to dFd'\ (p_2)\mid s\ (q_2),\qquad F\to dFd'\ (p_3)\mid LS\ (q_3),$$

with $p_i+q_i=1$ and $p_i,q_i>0$ for $i=1,2,3$. Here $s$ is an unpaired base and $d\,d'$ a base pair. The probability of a structure derived from $S$ is the product of the probabilities of the rules used. A random structure with $n$ nucleotides is drawn with these probabilities from the structures with $n$ nucleotides.

**Motifs.** A helix is a set of contiguous nested base pairs. A hairpin is a run of consecutive unpaired bases closed by one base pair. A bulge interrupts a helix with unpaired bases on one strand only. It is a left or a right bulge, by the side on which those bases are. An interior loop separates two helices with unpaired bases on both strands. A multiloop has three or more helices radiating from it. A multiloop has $r$ branches when it contains $r+1$ base pairs. The expected motif counts are the expected numbers of each of these motifs in a random structure with $n$ nucleotides.

**Proposition.** Let $p_i,q_i>0$ for $i=1,2,3$. Independently of the parameters, the expected motif counts satisfy, to leading order in $n$:
- left and right bulges have equal means;
- multiloops are one quarter of helices;
- hairpins equal interior loops plus multiloops;
- multiloops equal left bulges plus interior loops;
- multiloops with $r+1$ branches number fewer than half of those with $r\ge2$ branches.

## Expansion

The parameter-free relations come from the structure of the grammar: every helix ends in exactly one loop, and the loop types are determined by how $F\to LS$ unfolds. As a result, some ratios are rigid regardless of how the probabilities are trained. Comparing these predictions with ribosomal RNA structures shows which motif frequencies the model cannot reproduce, such as the fixed multiloop-to-helix ratio.

## Sources

- Svetlana Poznanovik, Christine E. Heitsch, "Asymptotic distribution of motifs in a stochastic context-free grammar model of RNA folding", arXiv:1204.3670 (2012), Corollary in Section 5 (Discussion), also stated in Section 2, <https://doi.org/10.48550/arXiv.1204.3670>.
