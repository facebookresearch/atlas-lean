# Vertex size

`‖P‖_v` is the least `ψ ≥ n` such that
`P = conv{x₁, …, x_k} + cone{y₁, …, y_l}` (the convex hull of the `xᵢ` plus the cone of all
nonnegative rational combinations of the `yⱼ`) with every `xᵢ` and every `yⱼ` of bit size at most
`ψ`; when `P` is an integer polyhedron (`P = P_I`), the generators `xᵢ` and `yⱼ` are required to
be integer vectors.
The empty generator representation (`k = l = 0`) describes `∅`, so `‖∅‖_v = n`. For a set with no
such representation the value is the junk value `0`. See Ben-Amram and Genaim, §2.1.
