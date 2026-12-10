# Fitness Class Matrix

The matrix `W` with entries `w i j = b j f i j - d i δ i j`, for birth rates `b`, death rates
`d` and the kernel `f` in which `f i j` is the probability that a birth to a parent of class `j`
produces an offspring of class `i`: the fitness-class equation reads `P' = W P`
(`field_eq_mulVec`; Basener and Sanford 2018, Section 4).
