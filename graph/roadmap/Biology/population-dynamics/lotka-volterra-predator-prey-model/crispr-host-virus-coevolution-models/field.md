# Field

The vector field of Model (1) at `(x, y, z)`, with immune-host immunity `p` evaluated at the
virus density `z`:
`ẋ = x (1 - l - a (x + y)) - b x z (1 - p(z)) + e s y z`,
`ẏ = y + l x - a y (x + y) - b y z (1 - s) - e s y z`,
`ż = z (-d + b M (x (1 - p(z)) + y (1 - s)) - b (x p(z) + y s))`,
for crowding coefficient `a`, encounter rate `b`, virus death rate `d`, immunity acquisition rate
`e`, immunity decay rate `l`, burst size `M` and innate immunity `s`.
