# A point edit moves letters along its position map

For a point edit `e`, a sequence `s`
and positions `p` and `q` with `e.track p = some q`, such that `e` is not a substitution at
position `p`, the edited sequence has at `q` the letter that `s` has at `p`:
`(e.apply s)[q]? = s[p]?`.

## Sources

- H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article 4, Methods, "Preliminaries" and "SD error model".
