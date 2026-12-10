# Reaction Quotient spec

Reaction quotient and thermodynamic equilibrium constant for finitely many species,
with real stoichiometric numbers, positive dimensionless relative activities, and positive
`R`, `T` and `F`.

The quotient is the product of activities to their stoichiometric powers, and its logarithm
is the stoichiometric sum of their logarithms. Activities may depend on temperature,
pressure, composition and reaction progress; the statement compares given activity vectors.
Equal participating activities give equal quotients; a change in their weighted logarithmic sum changes the quotient.

At reaction equilibrium, charge conservation and a common electric potential for all
participating charged species are sufficient to identify the quotient with
`thermodynamicEquilibriumConstant`.
The electrical correction displayed without these conditions explains the dependence on
potential difference for transfer of an ion. In the transfer clause, for an ion of nonzero
charge number `z` with the same electrochemical and standard chemical potentials in two phases
at electric potentials `φ₁` and `φ₂`, the activity ratio is `exp(-z F (φ₂ - φ₁) / (R T))`, an
injective function of the potential difference.

Scaling the reaction by a positive real number raises both the quotient and constant to
that power. Changing standard states multiplies both by the displayed factor; the constant
and any compared standard reaction potential must use the same `μ₀`. Here `μ₀` is prescribed
at the given temperature, so the electrical cancellation leaves no composition, pressure,
or phase-potential parameter in the constant.

## Sources

- H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition, §11.8.1, Eqs. (11.8.3)–(11.8.11), for the quotient, its logarithm, the equilibrium condition and the exponential formula for the constant; the source does not state the scaling, change-of-standard-state and potential-difference clauses, which are stated here without a source: https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/11%3A_Reactions_and_Other_Chemical_Processes/11.08%3A_The_Thermodynamic_Equilibrium_Constant
