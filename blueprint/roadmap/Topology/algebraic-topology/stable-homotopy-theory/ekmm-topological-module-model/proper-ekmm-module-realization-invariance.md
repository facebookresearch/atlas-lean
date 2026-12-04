# Proper EKMM module realization preserves equivalences

For a map $f_\bullet:M_\bullet\to N_\bullet$ between proper simplicial EKMM $R$-modules, if every $f_q$ is a homotopy equivalence of $R$-modules, then $|f_\bullet|$ is a homotopy equivalence. If every $f_q$ is a weak equivalence of the underlying spectra, then $|f_\bullet|$ is a weak equivalence of $R$-modules. These are the $R$-module cases of the proper-realization theorem; its unstructured-spectrum variant requires the source's additional tameness condition.

## Proof sketch

Build the realization by its skeletal pushouts. Properness supplies the degeneracy latching cofibrations, and the simplex-boundary cylinder lemma supplies the attaching cofibrations. Induction and the gluing theorem show each skeletal map is an equivalence. Passage through the sequential cofibration colimit proves the result for the full realization.

## Depends on

- [Proper simplicial ekmm module](proper-simplicial-ekmm-module.md)

## Expansion

Represent the exact EKMM simplex-boundary cylinder/cofibration lemma, gluing theorem and sequential cofibration-colimit weak-equivalence result used by this proof. The source-scoped statement is verified, but its full proof DAG remains open until those model-specific inputs are available.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS, 1997. — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), X Section 2, Lemma 2.3, Theorem 2.4 and complete skeletal-filtration proof, pp. 183–184.
