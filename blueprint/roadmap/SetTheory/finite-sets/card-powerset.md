# A finite set with n elements has 2^n subsets

If a finite set $s$ has $n$ elements, then the set of all subsets of $s$ has $2^n$ elements. Mathlib states it for finite sets of elements of a type $\alpha$, given as terms of $\operatorname{Finset} \alpha$: the number of elements of the finite set of all subsets of $s$ is $2^{|s|}$.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §10, Proposition 10.6 and Corollary 10.7 (2^|X| = |P(X)| for every set X). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the number of subsets of a finite set: `Finset.card_powerset`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Powerset.lean#L100-L102.
