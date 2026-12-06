# Guessing Run

Execute the guessing attack in an explicit primitive-cost model. The costed guess is
generated before the costed uniform sample. Two exponentiations, an inversion and a
multiplication construct the commitment, which is then communicated with the stored response.
`TimeM.bind` accumulates the charge of each executed primitive. Pure projections, pairing and
sequencing are free; their implementation overhead is included in the primitive charges.
