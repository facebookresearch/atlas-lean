# Modal formulas

For a type $\alpha$ of atoms, the formulas of basic modal logic over
$\alpha$ are generated as follows: every atom $p \in \alpha$ is a formula; falsity $\bot$ is a
formula; if $\varphi$ and $\psi$ are formulas then so is the implication $\varphi \to \psi$; and
if $\varphi$ is a formula then so is the necessity formula $\Box\varphi$.

## Remarks

**The source's version.** Blackburn and van Benthem, given "a collection of proposition symbols $\mathrm{PROP}=\{p,q,r,\ldots\}$, and modality symbols $\mathrm{MOD}=\{m,m',m'',\ldots\}$", "define the basic modal language (over this signature) as follows: $\phi::=p\mid\top\mid\bot\mid\neg\phi\mid\phi\wedge\psi\mid\phi\vee\psi\mid\phi\to\psi\mid\phi\leftrightarrow\psi\mid\langle m\rangle\phi\mid[m]\phi$", and continue: "There is redundancy in the way we have defined basic modal languages: we don’t need all these boolean connectives as primitives, and it will follow from the satisfaction definition given below that $[m]\phi$ is equivalent to $\neg\langle m\rangle\neg\phi$. But we won’t bother picking out a preferred set of primitives, as this is not relevant to our discussion. If there is only one modality in our language (that is, if MOD has only one element) we simply write $\Diamond$ and $\Box$ for its diamond and box forms." (Section 2.1, pp. 3–4). The statement is the language with one modality, with falsity, implication and the box as its only primitives.

There are no binders in this grammar. The arrow is part of the object language: forming $\varphi\to\psi$ does not assert derivability or semantic consequence. Negation and possibility are abbreviations, $\neg\varphi=(\varphi\to\bot)$ and $\Diamond\varphi=\neg\Box\neg\varphi$.

## Sources

- Patrick Blackburn and Johan van Benthem, "Modal logic: a semantic perspective", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning, Elsevier (2007), 1–84, <https://doi.org/10.1016/S1570-2464(07)80004-8>. The published version of the preprint cited next. Locators and quotations are those of ILLC Prepublication PP-2006-30.
- Patrick Blackburn and Johan van Benthem, "Modal Logic: A Semantic Perspective", ILLC Prepublication Series PP-2006-30, Institute for Logic, Language and Computation, University of Amsterdam (2006), Section 2.1 (First steps in relational semantics), <https://eprints.illc.uva.nl/id/eprint/205/1/PP-2006-30.text.pdf>.
