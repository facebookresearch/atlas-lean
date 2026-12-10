# Position

The backbone point at continuous residue coordinate `t`: with r = `radiusAngstrom`,
n = `residuesPerTurn` and p = `pitchAngstrom`, it is (r cos(2πt/n), r sin(2πt/n), p t/n), at
distance |r| from the third coordinate axis and at height p t/n along it. Division by zero
gives zero, so for n = 0 the point is (r, 0, 0) for every t. Integer coordinates mark
residues; when n ≠ 0, a turn advances `t` by n and the height by p.
