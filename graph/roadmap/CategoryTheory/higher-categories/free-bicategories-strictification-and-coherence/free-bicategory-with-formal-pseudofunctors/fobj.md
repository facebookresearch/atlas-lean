# FObj

Objects of the free bicategory with formal pseudofunctors.
Sorted by `S`: objects of sort `t` are either native `Ob t` or formal images `map F a`,
where `F : Fun s t` and `a : FObj Ob Fun s`.

Making `FObj` free (rather than taking an `objMap : Fun → Ob → Ob`) is load-bearing:
it lets `Hom.map` indices be constructor applications, so dependent pattern matching on `Hom` works.
