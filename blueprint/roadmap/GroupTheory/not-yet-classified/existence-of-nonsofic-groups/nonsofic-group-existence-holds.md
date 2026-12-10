# A nonsofic group in every type universe, as a statement

In each universe there is a group
$G$ that is not sofic in the sense of `IsSofic`; no countability of $G$ is required.

Pestov (2008) asked "Is every group sofic?" (Open question 3.8) and wrote that "it is still
unknown if every group is hyperlinear and/or sofic" (abstract).

Whether every group is sofic is Problem 21.86 of the Kourovka Notebook, which attributes the
question to M. Gromov and B. Weiss (submitted by A. Lubotzky). The Kourovka Notebook
(arXiv:1401.0300v49, 20 October 2026, p. 192) marks Problem 21.86 as solved, with the comment "No,
not every (AI solution by OpenAI: https://cdn.openai.com/pdf/ten-proofs-oai.pdf)", and cites
further examples in a 2026 preprint of G. Kun and A. Thom.

OpenAI's preprint *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6,
2026), unrefereed, claims in Chapter 3 ("Nonsofic groups exist"), Theorem 1.1 (p. 79), that the
unit group of the binary Leavitt algebra $L_{\mathbb F_2}(1, 2)$ is not sofic. F. Fournier-Facio
(arXiv:2608.02025), G. Kun and A. Thom (arXiv:2608.06222), and H. Sandhu and A. Thom
(arXiv:2610.24836), in unrefereed preprints, claim further nonsofic groups.

## Sources

- V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, Bull. Symbolic Logic 14 (2008), no. 4, 449–480, abstract and Open question 3.8; read in arXiv:0804.3968. https://arxiv.org/abs/0804.3968
- E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (20 October 2026), Problem 21.86, p. 192, https://arxiv.org/abs/1401.0300v49
- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6, 2026), a preprint, Chapter 3, Theorem 1.1 (p. 79). https://cdn.openai.com/pdf/ten-proofs-oai.pdf
- Claimed statement: `SoficGroups.SourceTopLevelCompressionFinal.exists_finitelyPresented_nonsofic_group`, in OpenAI's formal development `openai/ten-proofs` at `94bc0feb`, `ComparatorChallenges/D_NonSoficGroup.lean`, lines 30–33: a finitely presented group that is not sofic in that file's sense. https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/D_NonSoficGroup.lean#L30-L33
