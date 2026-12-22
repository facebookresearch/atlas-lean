# Undecidability of flat folding with a repeated binary tile

The input is a finite set of straight creases in a $2\times 1$ rectangle. Copy the set by translation and uniform scaling into each rectangle of the square binary tiling, keeping top and left fixed in direction. The paper is the open square. The question is whether the entire pattern has a flat folding, including a consistent ordering of the layers. There are no optional creases and no extra folding decisions at the boundary.

Instances are coded by natural numbers. A code is read in binary: after an initial $1$, each field $n$ is written as $n$ ones followed by a zero. A crease code begins with a positive denominator $d$ and a count. Each of the indicated records gives four natural numbers $a,b,c,e$ for distinct endpoints $(a/d,b/d)$ and $(c/d,e/d)$ in $[0,2]\times[0,1]$; only in the labeled version, each record has one more field ($0$ for mountain, $1$ for valley). The list is read as a set and may be empty. A code is well formed when it has exactly these fields and the copied open segments on the paper form a crease pattern, with coincident copies agreeing in label when labeled. Malformed codes, including $0$, are no-instances.

Eppstein's Theorem 7 states that this question is undecidable, separately for inputs with a mountain or valley label on every crease and for inputs without labels. In the first case the copies inherit the labels and must respect them. The finite pattern varies with the input. The source fixes no encoding; the one above is chosen here.

## Depends on

- [Binary Wang tilings](binary-wang-tilings.md) for the underlying square subdivision, without its colors.
- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Binary Wang tileability on the square and the half-plane](binary-wang-tileability-on-the-square-and-half-plane.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- Supply the undecidability result for the five-edge binary Wang problem that Eppstein attributes to Kari in Lemma 24, using Lemma 23 to pass from the half-plane to the square.
- Construct a circuit for a tile that tests membership of its five edge colors in the input set, with shared bits on common edges, free choices on exposed edges and rejection of unused color codes.
- Verify the conversion to creases in each labeling regime using the pleats and gates of Akitaya et al., including a common truth reference and failure to fold on a failed test (§6.4).
- Check the three-wire width ratio of Lemma 19, the grid and scale transition of Observations 20 and 21 and the alignment adjustments of §6.6 so that neighboring copies of one pattern connect at both scales.
- Establish both directions: extract matching colors from a folding, and obtain a global folding from a matching assignment by verifying tameness, a local flat folding and flat foldings of all nearby regions as required by Lemma 17.
- Verify a total computable mapping reduction for each regime into the crease codes above. Theorem 7 does not specify an encoding, so producing exact rational endpoints is part of this step.

For this last step, code a Wang input with the same field code as a count followed by that many five-tuples of natural color names (top, left, right, bottom left, bottom right), read as a set and possibly empty; malformed codes, including $0$, incomplete or extra fields, are no-instances. The reduction must send malformed Wang codes to $0$ and every well-formed input to a well-formed crease code that folds flat exactly when its tile set tiles the square.

## Sources

- David Eppstein, [*Computational Complexities of Folding*](https://arxiv.org/pdf/2410.07666v1), arXiv:2410.07666v1 (2024), pp. 2–4, §2 (folding and labels), §6.1, pp. 21–22 (tameness and Lemma 17), §§6.3–6.6, pp. 24–32 (repetition, circuits, Lemma 19, Observations 18, 20 and 21 and alignment), §6.7, pp. 33–34 (proof of Theorem 6), §6.8, pp. 34–35 (Lemmas 23 and 24, Theorem 7 and its reduction). The [arXiv listing](https://arxiv.org/abs/2410.07666v1) gives the journal reference [*Journal of Information Processing* 33 (2025), 954–973](https://doi.org/10.2197/ipsjjip.33.954) (not read; unverified).
- Eppstein, Lemma 24 and reference [39], attributes the tiling result to Jarkko Kari, [*The Tiling Problem Revisited (Extended Abstract)*](https://doi.org/10.1007/978-3-540-74593-8_6), MCU 2007, LNCS 4664, pp. 72–79 (not read; unverified).
- Eppstein, §6.4 and reference [1], credits the gadgets to Hugo A. Akitaya et al., [*Box Pleating Is Hard*](https://doi.org/10.1007/978-3-319-48532-4_15), JCDCGG 2015, LNCS 9943 (2016), pp. 167–179 (not read; unverified).
