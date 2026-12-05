# Surface mesh

A list of faces, each a list of vertices read cyclically: the face `f` has
the directed edges `(f[i], f[i + 1])`, with indices taken mod `f.length` (`directedEdgesOfFace`).
The faces are raw lists; `Valid` asks for polygons.
