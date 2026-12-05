# Controlled Step

The controlled one-step map `F`: a node of `U` moves to its node control, while a
node outside `U` applies its local map to the current state with every value coming
from `U` replaced by the corresponding edge control. Since each local map depends
only on in-neighbours (`hlocal` in the theorem below), the replacement only matters
along edges leaving `U`.
