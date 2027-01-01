# Symmetry of bounded semialgebraic sets with compact holomorphic quotient, as a statement

Let $V\subseteq\mathbb C^n$ be the common zero set of a family of complex polynomials. Let $U\subseteq V$ be relatively open, connected (hence nonempty), bounded, and semialgebraic in the real and imaginary coordinates, using finite Boolean combinations of polynomial equalities and strict inequalities. Suppose a discrete group acts properly on $U$ with compact orbit space. For each group element, its action on $U$ must extend holomorphically to an ambient neighborhood of each point of $U$. This is the statement that $U$ is smooth and biholomorphic to a bounded symmetric domain $D\subseteq\mathbb C^m$ for some $m\geq0$. Smoothness means there are relative neighborhoods biholomorphic to open subsets of complex affine space. The biholomorphisms are homeomorphisms with both directions locally extendable holomorphically in the ambient coordinates. Here $D$ is open, connected and bounded, and each point of $D$ is an isolated fixed point of a biholomorphic involution of $D$. The action need not be free and $V$ need not be smooth.

Kollár and Pardon (2012) ask: "Question 25. Let U be a semialgebraic bounded open subset of an affine variety. Assume that there is a group Γ acting properly discontinuously with compact quotient. Is U necessarily a bounded symmetric domain?" A positive answer has been claimed in an OpenAI preprint, "Symmetry of semialgebraic bounded domains with compact quotient" (24 September 2026).

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Release061.main` in the challenge file [lean/ComparatorChallenges/SymmetricDomains.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SymmetricDomains.lean#L47-L58), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SymmetricDomains.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- J. Kollár and J. Pardon, *Algebraic varieties with semialgebraic universal cover*, J. Topol. 5 (2012), 199–212, <https://doi.org/10.1112/jtopol/jts001>: Question 25; read in [arXiv:1104.2309v2](https://arxiv.org/abs/1104.2309v2).
- OpenAI, *Symmetry of semialgebraic bounded domains with compact quotient* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Symmetry-of-semialgebraic-bounded-domains-with-compact-quotient-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
