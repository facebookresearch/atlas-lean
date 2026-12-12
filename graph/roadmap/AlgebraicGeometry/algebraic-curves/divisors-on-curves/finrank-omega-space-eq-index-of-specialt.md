# The `K`-finrank of the Weil differentials of a divisor is its index of specialty

For a
divisor `D`, the space `Ω(D)` (`omegaSpace D`) of `K`-linear maps on the adèle space
`𝔸 = adeleSpace K F` vanishing on `adeleBddPrincipal K F D`, the sum of the adèles of `𝔸(D)` and
the diagonal elements of `F` that lie in `𝔸`, is the dual of the quotient
`𝔸 / adeleBddPrincipal K F D`. So its `K`-finrank equals `indexOfSpecialty D`, the `K`-finrank of
that quotient. When the quotient is finite-dimensional, both numbers are ordinary dimensions;
otherwise both are `0`, the value of `Module.finrank` on an infinite-dimensional space.

## Sources

- A. V. Sutherland, *Introduction to Arithmetic Geometry* (MIT 18.782), Lecture #22 notes, 21 November 2013 (<https://math.mit.edu/classes/18.782/2023sp/LectureNotes22.pdf>), Definition 22.12 and Lemma 22.13, p. 4: "For any divisor $D \in \operatorname{Div}_k F$ we have $\dim \Omega(D) = i(D)$", proved there for a quotient that is finite-dimensional by Theorem 22.11.
