# Rubiks Cube Instance

An instance `(n, faces, k)`: the side length `n`, the sticker colours, and the move budget
`k`. `faces` lists the six faces in the order `+x, -x, +y, -y, +z, -z`, so the face with normal
axis `a` and sign `s` is entry `2 a + (if s then 0 else 1)`; in it, `face[u][v]` is the colour
of the sticker whose cubie has coordinate `u` along axis `a + 1` and `v` along axis `a + 2`
(mod 3).
